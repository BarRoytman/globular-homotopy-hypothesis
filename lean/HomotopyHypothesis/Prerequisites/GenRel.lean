import HomotopyHypothesis.Prerequisites.PresheafDirected
import HomotopyHypothesis.Prerequisites.FiniteSets

/-!
# Finite systems of generators and relations

This file formalizes the section "Generators and relations" (`sec:genrel`) of the Prerequisites
chapter: finite systems of generators and relations over a small category (blueprint
`def:genrel-system`, `GenRelSystem`), their solutions in a presheaf and the image of a solution
under a morphism of presheaves (`def:genrel-solution`, `GenRelSystem.Solution`,
`GenRelSystem.Solution.map`), the solutions in the vertex of a colimit of presheaves over a
directed set (`lem:genrel-solutions-directed`), and the finiteness of the set of members of a list
(`lem:list-members-finite`).

A generator is a pair `(b, n)` of an object `b` and a natural number `n`, the label that tells
generators at the same object apart. A relation is a quintuple `(a, b, f, n, n')` of objects `a`,
`b`, a morphism `f : a → b` and two labels (`GenRelCode`); it asks that the restriction along `f`
of the generator `(b, n)` be the generator `(a, n')`. A system is a finite set of generators and a
finite set of relations whose generators belong to it. Because a generator carries its object, the
systems over `C` form a set, the set that indexes the finitely presentable models of
`Models/Presentable.lean`.

## Background

Recall from `Prerequisites/Free.lean` that a set `V` is finite (`IsFinite V`, `def:finite-set`)
when every family of natural numbers indexed by `V` has an upper bound, and from
`Prerequisites/PresheafDirected.lean` that over a directed set finitely many equations between
images of elements of one stage hold at a later stage (`IsColimit.exists_presheaf_stage_eq`), and
that a finite family of elements of the vertex of a colimit cocone of presheaves satisfying
finitely many equations between restrictions comes from such a family at one stage
(`IsColimit.exists_presheaf_stage_system`). A subset of a set `A` is a predicate on `A`, and the subset
itself is the subtype `{a // R a}`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CategoryTheory

/-- A relation of a system of generators and relations over a small category `C` (blueprint
`def:genrel-system`): objects `a` (`src`) and `b` (`tgt`), a morphism `f : a → b` (`mor`) and
labels `n` (`tgtLabel`) and `n'` (`srcLabel`); it relates the generator `(b, n)` and the generator
`(a, n')`. -/
structure GenRelCode (C : SmallCategory) where
  src : C.Obj
  tgt : C.Obj
  mor : C.Hom src tgt
  tgtLabel : Nat
  srcLabel : Nat

/-- **Finite system of generators and relations** (blueprint `def:genrel-system`) over a small
category `C`: a set `G` of generators, pairs `(b, n)` of an object `b` and a natural number `n`
(`gen b n` says that `(b, n) ∈ G`), and a set `R` of relations `(a, b, f, n, n')` with
`f : a → b` (`rel`), both finite (`gen_finite`, `rel_finite`), such that for every relation
`(a, b, f, n, n') ∈ R` the pairs `(b, n)` and `(a, n')` are generators (`rel_tgt`, `rel_src`). -/
structure GenRelSystem (C : SmallCategory) where
  gen : C.Obj → Nat → Prop
  rel : GenRelCode C → Prop
  gen_finite : IsFinite {w : C.Obj × Nat // gen w.1 w.2}
  rel_finite : IsFinite {r : GenRelCode C // rel r}
  rel_tgt : ∀ r : GenRelCode C, rel r → gen r.tgt r.tgtLabel
  rel_src : ∀ r : GenRelCode C, rel r → gen r.src r.srcLabel

namespace GenRelSystem

variable {C : SmallCategory} (D : GenRelSystem C)

/-- **Solution of a system of generators and relations** (blueprint `def:genrel-solution`, part
(1)): for a presheaf `Y` on `C`, an element `y_{(b,n)} ∈ Y(b)` (`elt b n`) for every generator
`(b, n)` of `D`, such that `Y(f)(y_{(b,n)}) = y_{(a,n')}` for every relation `(a, b, f, n, n')` of
`D` (`relation`). -/
structure Solution (Y : Presheaf C) where
  elt : (b : C.Obj) → (n : Nat) → D.gen b n → Y.obj b
  relation : ∀ (r : GenRelCode C) (h : D.rel r),
    Y.restrict r.mor (elt r.tgt r.tgtLabel (D.rel_tgt r h)) = elt r.src r.srcLabel (D.rel_src r h)

variable {D}

/-- Two solutions with the same element at every generator are equal (no blueprint node of its
own). -/
theorem Solution.ext {Y : Presheaf C} {s t : D.Solution Y}
    (h : ∀ (b : C.Obj) (n : Nat) (hg : D.gen b n), s.elt b n hg = t.elt b n hg) : s = t := by
  cases s with
  | mk se sr =>
    cases t with
    | mk te tr =>
      have hst : se = te := funext fun b => funext fun n => funext fun hg => h b n hg
      subst hst
      rfl

/-- The element of a solution at a generator depends only on the label, not on the proof that
`(b, n)` is a generator: if `n = n'` then `y_{(b,n)} = y_{(b,n')}` (no blueprint node of its own). -/
theorem Solution.elt_congr {Y : Presheaf C} (s : D.Solution Y) {b : C.Obj} {n n' : Nat}
    (e : n = n') (h : D.gen b n) (h' : D.gen b n') : s.elt b n h = s.elt b n' h' := by
  subst e
  rfl

/-- **The image of a solution** (blueprint `def:genrel-solution`, part (2)): for a morphism of
presheaves `φ : Y → Y'` and a solution `y` of `D` in `Y`, the solution `φ(y)` of `D` in `Y'` with
`φ(y)_{(b,n)} = φ_b(y_{(b,n)})`; it satisfies the relations because `φ` is natural. -/
def Solution.map {Y Y' : Presheaf C} (φ : PresheafHom Y Y') (s : D.Solution Y) :
    D.Solution Y' where
  elt b n hg := φ.app b (s.elt b n hg)
  relation r h := Eq.trans (φ.naturality r.mor _).symm (congrArg (φ.app r.src) (s.relation r h))

/-- The image of a solution under `φ` has the elements `φ_b(y_{(b,n)})`, by definition
(`def:genrel-solution`; no blueprint node of its own). -/
theorem Solution.map_elt {Y Y' : Presheaf C} (φ : PresheafHom Y Y') (s : D.Solution Y)
    (b : C.Obj) (n : Nat) (hg : D.gen b n) : (s.map φ).elt b n hg = φ.app b (s.elt b n hg) := rfl

/-- The image of a solution under a composite is the image of its image, `(ψ ∘ φ)(y) = ψ(φ(y))`,
by definition (`def:genrel-solution`; no blueprint node of its own). -/
theorem Solution.map_comp {Y Y' Y'' : Presheaf C} (ψ : PresheafHom Y' Y'')
    (φ : PresheafHom Y Y') (s : D.Solution Y) :
    s.map (PresheafHom.comp ψ φ) = (s.map φ).map ψ := rfl

end GenRelSystem

section Directed

variable {C : SmallCategory} {I : Type} {O : DirectedOrder I} {F : Functor O.cat (presheafCat C)}

open GenRelSystem

/-- **Solutions in a colimit over a directed set** (blueprint `lem:genrel-solutions-directed`,
part (1)): for a colimit cocone `c` under a diagram `F` of presheaves over a directed set and a
finite system of generators and relations `D`, every solution `y` of `D` in the vertex is `c_k(t)`
for some `k` and some solution `t` of `D` in `F(k)`. It is `lem:presheaf-directed-system` for the
finite set of generators, with the elements `y_{(b,n)}`, and the finite set of relations, the
relation `(a, b, f, n, n')` asking `f^* y_{(b,n)} = id_a^* y_{(a,n')}`. -/
theorem IsColimit.exists_genRel_solution {c : Cocone F} (hc : IsColimit c) (D : GenRelSystem C)
    (s : D.Solution c.pt) : ∃ (k : I) (t : D.Solution (F.obj k)), t.map (c.leg k) = s := by
  obtain ⟨k, x, hx, hrel⟩ := hc.exists_presheaf_stage_system D.gen_finite D.rel_finite
    (fun w => w.1.1) (fun r => ⟨(r.1.tgt, r.1.tgtLabel), D.rel_tgt r.1 r.2⟩)
    (fun r => ⟨(r.1.src, r.1.srcLabel), D.rel_src r.1 r.2⟩) (fun r => r.1.src) (fun r => r.1.mor)
    (fun r => C.id r.1.src) (fun w => s.elt w.1.1 w.1.2 w.2)
    (fun r => Eq.trans (s.relation r.1 r.2) (c.pt.restrict_id r.1.src _).symm)
  refine ⟨k, { elt := fun b n hg => x ⟨(b, n), hg⟩
               relation := fun r h => Eq.trans (hrel ⟨r, h⟩) ((F.obj k).restrict_id r.src _) }, ?_⟩
  exact Solution.ext (fun b n hg => hx ⟨(b, n), hg⟩)

/-- **Solutions in a colimit over a directed set** (blueprint `lem:genrel-solutions-directed`,
part (2)): for a colimit cocone `c` under a diagram `F` of presheaves over a directed set, a finite
system of generators and relations `D` and solutions `t`, `t'` of `D` in `F(i)` with
`c_i(t) = c_i(t')`, there is `k ≥ i` with `F(i ≤ k)(t) = F(i ≤ k)(t')`. The finitely many
equations `c_i(t_w) = c_i(t'_w)` hold at one later stage (`IsColimit.exists_presheaf_stage_eq`). -/
theorem IsColimit.genRel_solution_eq_eventually {c : Cocone F} (hc : IsColimit c)
    (D : GenRelSystem C) {i : I} (t t' : D.Solution (F.obj i))
    (h : t.map (c.leg i) = t'.map (c.leg i)) :
    ∃ (k : I) (hk : O.le i k), t.map (F.map (PLift.up hk)) = t'.map (F.map (PLift.up hk)) := by
  obtain ⟨k, hik, hk⟩ := hc.exists_presheaf_stage_eq D.gen_finite (fun w => w.1.1)
    (fun w => t.elt w.1.1 w.1.2 w.2) (fun w => t'.elt w.1.1 w.1.2 w.2)
    (fun w => congrArg (fun s : D.Solution c.pt => s.elt w.1.1 w.1.2 w.2) h)
  exact ⟨k, hik, Solution.ext (fun b n hg => hk ⟨(b, n), hg⟩)⟩

end Directed

/-- **The members of a list form a finite set** (blueprint `lem:list-members-finite`): for a list
`L` of elements of a set `α`, the set of members of `L` is finite. By induction on `L`: the empty
list has no members, and the members of `x :: L` are `x` and the members of `L`
(`lem:finite-set-small`, `lem:finite-set-unions`). -/
theorem isFinite_mem_list {α : Type} (L : List α) : IsFinite {a // a ∈ L} := by
  induction L with
  | nil => exact isFinite_subtype_mono isFinite_subtype_false (fun _ h => absurd h List.not_mem_nil)
  | cons x L ih =>
    exact isFinite_subtype_mono (isFinite_subtype_or (isFinite_subtype_eq x) ih)
      (fun _ h => List.mem_cons.mp h)

end HomotopyHypothesis.CategoryTheory
