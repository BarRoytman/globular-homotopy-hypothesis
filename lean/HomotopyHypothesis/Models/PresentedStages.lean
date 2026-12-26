import HomotopyHypothesis.Models.Presentable

/-!
# The stages of a model

This file formalizes the stages of the proof of the lemma `lem:model-directed-presented` of the
section "Finitely presentable models" (`sec:models-presentable`) of the chapter on models: every
model `X` is the vertex of a colimit cocone, over a directed set, of models presented by finite
systems of generators and relations. The declarations here have no blueprint node of their own;
they are the constructions that the blueprint proof describes, and `Models/PresentedColimit.lean`
assembles them.

A stage of `X` (`Stage X`) is a pair of a list `L` of elements of `X`, pairs `(b, x)` with
`x ∈ X(b)` (`Elt X`), and a list `M` of morphisms of elements, quadruples `(a, b, f, y)` with
`f : a → b` and `y ∈ X(b)` (`EltMor X`), each relating the element `(b, y)` to its restriction
`(a, X(f)(y))` along `f`. Stages are ordered by inclusion of the sets of members
of both lists (`stageOrder X`), a directed set: two stages are below the concatenation of their
lists. Each member `v` of `L` gets a label, a position at which `v` occurs in `L`, chosen once
(`stageLabel L v`); two members with the same label are equal (`stageLabel_inj`). The system of
generators and relations of a stage (`stageSystem s`) has the generators `(b, ℓ)` for the members
`(b, x)` of `L` with label `ℓ`, and a relation `(a, b, f, ℓ, ℓ')` for every member `(a, b, f, y)` of
`M` whose two elements `(b, y)` and `(a, X(f)(y))` are members of `L`, with labels `ℓ` and `ℓ'`. Its
solution in `X` (`stageSolution s`) sends the generator `(b, ℓ)` to the element of `L` it labels.

Lists are used instead of finite sets so that labels can be chosen without enumerating a finite
set: a label is a position in the list.

For a family `Q` assigning to every system `D` a model `Q_D` with a solution `g_D`, the element
`genAt s b x` is the generator of `Q_{D(s)}` that stands for the member `(b, x)` of the stage `s`,
and for `s ≤ s'` the solution `stageTransfer h` of the system of `s` in `Q_{D(s')}` sends each
generator of `s` to the generator of `s'` that stands for the same element of `X`.

## Background

Recall from `Prerequisites/GenRel.lean` that a finite system of generators and relations
(`GenRelSystem`) has generators `(b, n)` and relations `GenRelCode`s `(a, b, f, n, n')`, and that a
solution (`GenRelSystem.Solution`) is a family of elements satisfying the relations; and from
`Prerequisites/Directed.lean` that a directed set (`DirectedOrder`) is a set with a reflexive,
transitive relation in which any two elements have an upper bound.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular GenRelSystem

variable {E : GlobularExtension} (X : Mod E)

/-- An element of the model `X` together with its object: a pair `(b, x)` with `x ∈ X(b)`. -/
abbrev Elt : Type := Σ b : E.cat.Obj, X.val.obj b

/-- A morphism of elements of the model `X`: a morphism `f : a → b` of `E` (`mor`) and an element
`y ∈ X(b)` (`elt`), from the element `(a, X(f)(y))` to the element `(b, y)`. -/
structure EltMor where
  src : E.cat.Obj
  tgt : E.cat.Obj
  mor : E.cat.Hom src tgt
  elt : X.val.obj tgt

/-- The stages of the model `X`: pairs of a list of elements and a list of morphisms of
elements. -/
abbrev Stage : Type := List (Elt X) × List (EltMor X)

/-- The directed set of the stages of `X`: `(L, M) ≤ (L', M')` when every member of `L` is a member
of `L'` and every member of `M` is a member of `M'`. Two stages are below the pair of the
concatenated lists, and the pair of empty lists is a stage. -/
def stageOrder : DirectedOrder (Stage X) where
  le s s' := (∀ v : Elt X, v ∈ s.1 → v ∈ s'.1) ∧ ∀ q : EltMor X, q ∈ s.2 → q ∈ s'.2
  le_refl _ := ⟨fun _ h => h, fun _ h => h⟩
  le_trans h h' := ⟨fun v hv => h'.1 v (h.1 v hv), fun q hq => h'.2 q (h.2 q hq)⟩
  upper s s' := ⟨(s.1 ++ s'.1, s.2 ++ s'.2),
    ⟨fun _ hv => List.mem_append.mpr (Or.inl hv), fun _ hq => List.mem_append.mpr (Or.inl hq)⟩,
    ⟨fun _ hv => List.mem_append.mpr (Or.inr hv), fun _ hq => List.mem_append.mpr (Or.inr hq)⟩⟩
  nonempty := ⟨([], [])⟩

variable {X}

open Classical in
/-- The label of an element `v` in a list `L` of elements: a position at which `v` occurs in `L`,
chosen once, and `0` if `v` does not occur in `L`. -/
noncomputable def stageLabel (L : List (Elt X)) (v : Elt X) : Nat :=
  if h : v ∈ L then Classical.choose (List.mem_iff_getElem?.mp h) else 0

/-- A member `v` of `L` occurs in `L` at its label. -/
theorem stageLabel_spec {L : List (Elt X)} {v : Elt X} (h : v ∈ L) :
    L[stageLabel L v]? = some v := by
  have e : stageLabel L v = Classical.choose (List.mem_iff_getElem?.mp h) :=
    dite_eq_left h
  rw [e]
  exact Classical.choose_spec (List.mem_iff_getElem?.mp h)

/-- Two members of `L` with the same label are equal. -/
theorem stageLabel_inj {L : List (Elt X)} {v v' : Elt X} (h : v ∈ L) (h' : v' ∈ L)
    (e : stageLabel L v = stageLabel L v') : v = v' := by
  have h₁ : L[stageLabel L v']? = some v := Eq.trans (congrArg (fun k => L[k]?) e.symm)
    (stageLabel_spec h)
  exact Option.some.inj (Eq.trans h₁.symm (stageLabel_spec h'))

/-- Two members `(b, x)` and `(b, y)` of `L` at the same object with the same label are equal,
`x = y`. -/
theorem stageLabel_inj_elt {L : List (Elt X)} {b : E.cat.Obj} {x y : X.val.obj b}
    (hx : (⟨b, x⟩ : Elt X) ∈ L) (hy : (⟨b, y⟩ : Elt X) ∈ L)
    (e : stageLabel L ⟨b, x⟩ = stageLabel L ⟨b, y⟩) : x = y :=
  eq_of_heq (Sigma.mk.inj (stageLabel_inj hx hy e)).2

/-- The relation of a morphism of elements `(a, b, f, y)` in a list `L` of elements: the quintuple
`(a, b, f, ℓ, ℓ')` with `ℓ` the label of `(b, y)` and `ℓ'` the label of `(a, X(f)(y))`. -/
noncomputable def relCodeOf (L : List (Elt X)) (q : EltMor X) : GenRelCode E.cat :=
  ⟨q.src, q.tgt, q.mor, stageLabel L ⟨q.tgt, q.elt⟩,
    stageLabel L ⟨q.src, X.val.restrict q.mor q.elt⟩⟩

/-- **The system of generators and relations of a stage** `s = (L, M)`: the generators `(b, ℓ)`
with `ℓ` the label of a member `(b, x)` of `L`, and the relations `(a, b, f, ℓ, ℓ')` of the members
`(a, b, f, y)` of `M` whose elements `(b, y)` and `(a, X(f)(y))` are members of `L`. Both sets are
images of the finite sets of members of the lists (`lem:list-members-finite`). -/
noncomputable def stageSystem (s : Stage X) : GenRelSystem E.cat where
  gen b n := ∃ x : X.val.obj b, (⟨b, x⟩ : Elt X) ∈ s.1 ∧ stageLabel s.1 ⟨b, x⟩ = n
  rel r := ∃ q : EltMor X, q ∈ s.2 ∧ (⟨q.tgt, q.elt⟩ : Elt X) ∈ s.1 ∧
    (⟨q.src, X.val.restrict q.mor q.elt⟩ : Elt X) ∈ s.1 ∧ relCodeOf s.1 q = r
  gen_finite := isFinite_subtype_mono
    (isFinite_subtype_exists (isFinite_mem_list s.1)
      (fun v (w : E.cat.Obj × Nat) => w = (v.1.1, stageLabel s.1 v.1))
      (fun v => isFinite_subtype_eq _))
    (fun w hw => Exists.elim hw fun x hx => ⟨⟨⟨w.1, x⟩, hx.1⟩, congrArg (Prod.mk w.1) hx.2.symm⟩)
  rel_finite := isFinite_subtype_mono
    (isFinite_subtype_exists (isFinite_mem_list s.2)
      (fun q (r : GenRelCode E.cat) => r = relCodeOf s.1 q.1) (fun q => isFinite_subtype_eq _))
    (fun _ hr => Exists.elim hr fun q hq => ⟨⟨q, hq.1⟩, hq.2.2.2.symm⟩)
  rel_tgt r hr := by
    obtain ⟨q, _, ht, _, e⟩ := hr
    subst e
    exact ⟨q.elt, ht, rfl⟩
  rel_src r hr := by
    obtain ⟨q, _, _, hs, e⟩ := hr
    subst e
    exact ⟨X.val.restrict q.mor q.elt, hs, rfl⟩

/-- The element of `X` labelled by a generator `(b, n)` of the system of a stage. -/
noncomputable def stageElt (s : Stage X) {b : E.cat.Obj} {n : Nat}
    (h : (stageSystem s).gen b n) : X.val.obj b :=
  Classical.choose h

/-- The element labelled by a generator `(b, n)` is a member of the list, with label `n`. -/
theorem stageElt_spec (s : Stage X) {b : E.cat.Obj} {n : Nat} (h : (stageSystem s).gen b n) :
    (⟨b, stageElt s h⟩ : Elt X) ∈ s.1 ∧ stageLabel s.1 ⟨b, stageElt s h⟩ = n :=
  Classical.choose_spec h

/-- The element labelled by the label `n` of a member `(b, x)` is `x`. -/
theorem stageElt_eq (s : Stage X) {b : E.cat.Obj} {x : X.val.obj b} {n : Nat}
    (hx : (⟨b, x⟩ : Elt X) ∈ s.1) (hn : stageLabel s.1 ⟨b, x⟩ = n)
    (h : (stageSystem s).gen b n) : stageElt s h = x :=
  stageLabel_inj_elt (stageElt_spec s h).1 hx (Eq.trans (stageElt_spec s h).2 hn.symm)

/-- **The solution of the system of a stage in `X`**: the generator `(b, n)` goes to the element it
labels. A relation `(a, b, f, ℓ, ℓ')` of a member `(a, b, f, y)` relates the labels of `(b, y)` and
`(a, X(f)(y))`, which go back to `y` and `X(f)(y)`. -/
noncomputable def stageSolution (s : Stage X) : (stageSystem s).Solution X.val where
  elt _ _ h := stageElt s h
  relation r hr := by
    obtain ⟨q, _, ht, hs, e⟩ := hr
    subst e
    exact Eq.trans (congrArg (X.val.restrict q.mor) (stageElt_eq s ht rfl _))
      (stageElt_eq s hs rfl _).symm

/-- Two solutions of the system of a stage `(L, M)` are equal if they agree at the generators
`(b, ℓ)` labelling the members `(b, x)` of `L`: every generator is one of these. -/
theorem stage_solution_ext (s : Stage X) {Y : Presheaf E.cat}
    {t t' : (stageSystem s).Solution Y}
    (h : ∀ (b : E.cat.Obj) (x : X.val.obj b) (hx : (⟨b, x⟩ : Elt X) ∈ s.1),
      t.elt b (stageLabel s.1 ⟨b, x⟩) ⟨x, hx, rfl⟩ = t'.elt b (stageLabel s.1 ⟨b, x⟩) ⟨x, hx, rfl⟩) :
    t = t' := by
  refine Solution.ext (fun b n hg => ?_)
  obtain ⟨x, hx, e⟩ := hg
  subst e
  exact h b x hx

/-! ### Generators standing for elements -/

section Family

variable (Q : GenRelSystem E.cat → Mod E) (g : (D : GenRelSystem E.cat) → D.Solution (Q D).val)

/-- The generator of `Q_{D(s)}` standing for a member `(b, x)` of the list of a stage `s`: the
element of `g_{D(s)}` at the generator `(b, ℓ)`, `ℓ` the label of `(b, x)`. -/
noncomputable def genAt (s : Stage X) (b : E.cat.Obj) (x : X.val.obj b) (hx : (⟨b, x⟩ : Elt X) ∈ s.1) :
    (Q (stageSystem s)).val.obj b :=
  (g (stageSystem s)).elt b (stageLabel s.1 ⟨b, x⟩) ⟨x, hx, rfl⟩

variable {Q g}

/-- The generator standing for an element depends only on the element. -/
theorem genAt_congr {s : Stage X} {b : E.cat.Obj} {x y : X.val.obj b} (e : x = y)
    (hx : (⟨b, x⟩ : Elt X) ∈ s.1) (hy : (⟨b, y⟩ : Elt X) ∈ s.1) :
    genAt Q g s b x hx = genAt Q g s b y hy := by
  subst e
  rfl

/-- The element of `g_{D(s)}` at a generator `(b, n)` is the generator standing for the element
that `(b, n)` labels. -/
theorem elt_eq_genAt (s : Stage X) {b : E.cat.Obj} {n : Nat} (h : (stageSystem s).gen b n) :
    (g (stageSystem s)).elt b n h = genAt Q g s b (stageElt s h) (stageElt_spec s h).1 :=
  Solution.elt_congr (g (stageSystem s)) (stageElt_spec s h).2.symm h _

/-- The relation of a member `(a, b, f, y)` of `M`: the restriction along `f` of the generator
standing for `(b, y)` is the generator standing for `(a, X(f)(y))`. -/
theorem genAt_rel (s : Stage X) (q : EltMor X) (hq : q ∈ s.2)
    (ht : (⟨q.tgt, q.elt⟩ : Elt X) ∈ s.1) (hs : (⟨q.src, X.val.restrict q.mor q.elt⟩ : Elt X) ∈ s.1) :
    (Q (stageSystem s)).val.restrict q.mor (genAt Q g s q.tgt q.elt ht)
      = genAt Q g s q.src (X.val.restrict q.mor q.elt) hs :=
  (g (stageSystem s)).relation (relCodeOf s.1 q) ⟨q, hq, ht, hs, rfl⟩

/-- **The transfer of the generators along `s ≤ s'`**: the solution of the system of `s` in
`Q_{D(s')}` sending the generator of `s` that labels an element to the generator of `s'` standing
for the same element. It satisfies the relations of `s` because they are relations of `s'`. -/
noncomputable def stageTransfer {s s' : Stage X} (h : (stageOrder X).le s s') :
    (stageSystem s).Solution (Q (stageSystem s')).val where
  elt _ _ hg := genAt Q g s' _ (stageElt s hg) (h.1 _ (stageElt_spec s hg).1)
  relation r hr := by
    obtain ⟨q, hq, ht, hs, e⟩ := hr
    subst e
    refine Eq.trans (congrArg ((Q (stageSystem s')).val.restrict q.mor)
      (genAt_congr (stageElt_eq s ht rfl _) _ (h.1 _ ht))) ?_
    refine Eq.trans (genAt_rel s' q (h.2 q hq) (h.1 _ ht) (h.1 _ hs)) ?_
    exact (genAt_congr (stageElt_eq s hs rfl _) _ (h.1 _ hs)).symm

/-- The transfer sends the generator standing for a member `(b, x)` of `s` to the generator of
`s'` standing for `(b, x)`. -/
theorem stageTransfer_elt {s s' : Stage X} (h : (stageOrder X).le s s') {b : E.cat.Obj}
    {x : X.val.obj b} (hx : (⟨b, x⟩ : Elt X) ∈ s.1) :
    (stageTransfer (Q := Q) (g := g) h).elt b (stageLabel s.1 ⟨b, x⟩) ⟨x, hx, rfl⟩
      = genAt Q g s' b x (h.1 _ hx) :=
  genAt_congr (stageElt_eq s hx rfl _) (h.1 _ (stageElt_spec s ⟨x, hx, rfl⟩).1) (h.1 _ hx)

end Family

end HomotopyHypothesis.Model
