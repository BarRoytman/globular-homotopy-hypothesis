import HomotopyHypothesis.Globular.ExtColimCategory

/-!
# The colimit of a diagram of globular extensions: morphisms given by morphisms of stages

This file formalizes blueprint `def:ext-colim-stage-hom`, `lem:ext-colim-stage-hom-leg`,
`lem:ext-colim-stage-hom` and `lem:ext-colim-normal-form` of the section "Colimits of diagrams of
globular extensions" (`sec:ext-colimits`). In the setting of the section
(`Globular/ExtColimObjects.lean`), `I` is a directed set and `E` a diagram of globular extensions
over `I`, with stages `E_i` and morphisms `F_{ij} : E_i → E_j`; `L_∞` is the colimit category and
`λ_i : E_i → L_∞` are its legs (`Globular/ExtColimCategory.lean`).

For an index `k`, a morphism `f : a → b` of `E_k` and objects `q`, `q'` of `L_∞` with `λ_k(a) = q`
and `λ_k(b) = q'`, the arrow class `[k, f]` is a morphism `[f] : q → q'` of `L_∞` (`stageHom`). The
two equations are hypotheses, so `[f]` is formed without transporting `f` (blueprint
`rem:ext-colim-local`). Where an endpoint equation of a morphism in a statement follows from the
other hypotheses, it is formed inside the statement: `stageHom_comp` takes one proof of
`λ_k(b) = q'` for both factors, and `stageHom_push`, `stageHom_conj` and `exists_normal` form the
endpoint equations of the new morphism. The proofs are those of the blueprint.

The normal forms of blueprint `lem:ext-colim-normal-form` (2) (`exists_normal`) are the form in
which the proof that the legs carry colimits of table diagrams to colimits (blueprint
`lem:ext-colim-leg-tables`, in `Globular/ExtColimTables.lean`) brings finitely many morphisms to one
stage, between the images of given objects.

## Background

Recall from `Globular/ExtColimObjects.lean` and `Globular/ExtColimCategory.lean`, where the functor
`S` is the diagram `E`, that `Obj S` is the set of object classes; `objOf S k a` is the class
`[k, a]` of an object `a` of `E_k`, which is `λ_k(a)` by definition (`leg_obj`), and `arrOf S k f`
the class `[k, f]` of a morphism `f` of `E_k`; `transition S h` is the underlying functor of
`F_{kk'}`, for `h` the proof of `k ≤ k'`; `cat S` is the category `L_∞`, whose morphisms `q → q'`
are the arrow classes with source `q` and target `q'`; and `leg S k` is the leg `λ_k`. Recall from
`Prerequisites/Iso.lean` that for equations `e₁ : a = a'` and `e₂ : b = b'` of objects and a
morphism `f : a → b`, `conj e₁ e₂ f : a' → b'` is `f` read through the two equations (blueprint
`rem:transport`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular.ExtColim

open HomotopyHypothesis.CategoryTheory

variable {I : Type} {O : DirectedOrder I} (S : Functor O.cat extCat)

/-! ### Morphisms given by morphisms of stages -/

/-- The morphism of the colimit category given by a morphism of a stage (blueprint
`def:ext-colim-stage-hom`): for a diagram `E` of globular extensions over a directed set `I`, an
index `k`, a morphism `f : a → b` of `E_k`, and objects `q`, `q'` of `L_∞` with `λ_k(a) = q` and
`λ_k(b) = q'`, the morphism `[f] : q → q'` of `L_∞` whose arrow class is `[k, f]`. Its source and
target are `λ_k(a) = [k, a]` and `λ_k(b) = [k, b]` by definition of the leg. -/
def stageHom {q q' : Obj S} (k : I) {a b : (S.obj k).cat.Obj} (f : (S.obj k).cat.Hom a b)
    (h₁ : (leg S k).obj a = q) (h₂ : (leg S k).obj b = q') : (cat S).Hom q q' :=
  ⟨arrOf S k f, (src_arrOf S k f).trans h₁, (tgt_arrOf S k f).trans h₂⟩

/-- The arrow class of the morphism given by a morphism of a stage (blueprint
`def:ext-colim-stage-hom`): for a diagram `E` of globular extensions over a directed set `I`, an
index `k`, a morphism `f : a → b` of `E_k`, and objects `q`, `q'` of `L_∞` with `λ_k(a) = q` and
`λ_k(b) = q'`, the arrow class of `[f]` is `[k, f]` (unfolding equation, by `rfl`; no blueprint node
of its own). -/
theorem stageHom_val {q q' : Obj S} (k : I) {a b : (S.obj k).cat.Obj}
    (f : (S.obj k).cat.Hom a b) (h₁ : (leg S k).obj a = q) (h₂ : (leg S k).obj b = q') :
    (stageHom S k f h₁ h₂).val = arrOf S k f := rfl

/-- The leg on a morphism is the morphism that morphism gives (blueprint
`lem:ext-colim-stage-hom-leg` (1)): for a diagram `E` of globular extensions over a directed set
`I`, an index `k` and a morphism `f : a → b` of `E_k`, `λ_k(f) = [f]` as morphisms
`λ_k(a) → λ_k(b)`. Both have the arrow class `[k, f]`, by definition. -/
theorem leg_map_eq_stageHom (k : I) {a b : (S.obj k).cat.Obj} (f : (S.obj k).cat.Hom a b) :
    (leg S k).map f = stageHom S k f rfl rfl := rfl

/-- Pushing to a later stage does not change the morphism (blueprint `lem:ext-colim-stage-hom` (1)):
for a diagram `E` of globular extensions over a directed set `I`, indices `k ≤ k'`, a morphism
`f : a → b` of `E_k`, and objects `q`, `q'` of `L_∞` with `λ_k(a) = q` and `λ_k(b) = q'`,
`[f] = [F_{kk'}(f)]`, the latter a morphism `q → q'` by the endpoint equations
`λ_{k'}(F_{kk'}(a)) = λ_k(a) = q` and `λ_{k'}(F_{kk'}(b)) = λ_k(b) = q'`. The arrow classes `[k, f]`
and `[k', F_{kk'}(f)]` are equal (`arrOfT_push`). -/
theorem stageHom_push {q q' : Obj S} {k k' : I} (h : O.le k k') {a b : (S.obj k).cat.Obj}
    (f : (S.obj k).cat.Hom a b) (h₁ : (leg S k).obj a = q) (h₂ : (leg S k).obj b = q') :
    stageHom S k f h₁ h₂ = stageHom S k' ((S.map (X := k) (Y := k') ⟨h⟩).functor.map f)
      ((objOf_push S h a).trans h₁) ((objOf_push S h b).trans h₂) :=
  Subtype.ext (arrOfT_push S h ⟨a, b, f⟩).symm

/-- Composition of morphisms given by composable morphisms of one stage (blueprint
`lem:ext-colim-stage-hom` (2)): for a diagram `E` of globular extensions over a directed set `I`, an
index `k`, morphisms `f : a → b` and `g : b → c` of `E_k`, and objects `q`, `q'`, `q''` of `L_∞`
with `λ_k(a) = q`, `λ_k(b) = q'` and `λ_k(c) = q''`, `[g] ∘ [f] = [g ∘ f]`. One proof of
`λ_k(b) = q'` serves both factors. The composite in `L_∞` is computed by this presentation at the
common stage `k` (`compHom_val`). -/
theorem stageHom_comp {q q' q'' : Obj S} (k : I) {a b c : (S.obj k).cat.Obj}
    (f : (S.obj k).cat.Hom a b) (g : (S.obj k).cat.Hom b c) (h₁ : (leg S k).obj a = q)
    (h₂ : (leg S k).obj b = q') (h₃ : (leg S k).obj c = q'') :
    (cat S).comp (stageHom S k g h₂ h₃) (stageHom S k f h₁ h₂)
      = stageHom S k ((S.obj k).cat.comp g f) h₁ h₃ := by
  apply Subtype.ext
  show (compHom S (stageHom S k g h₂ h₃) (stageHom S k f h₁ h₂)).val
    = arrOf S k ((S.obj k).cat.comp g f)
  exact compHom_val S ⟨k, a, b, c, f, g, rfl, rfl, rfl⟩

/-- Reading a morphism of a stage through equations of its endpoints does not change the morphism it
gives (blueprint `lem:ext-colim-stage-hom-leg` (2)): for a diagram `E` of globular extensions over a
directed set `I`, an index `k`, equations `e₁ : a = a'` and `e₂ : b = b'` of objects of `E_k`, a
morphism `f : a → b` of `E_k`, and objects `q`, `q'` of `L_∞` with `λ_k(a) = q` and `λ_k(b) = q'`,
the morphism given by `f` read through `e₁` and `e₂`, a morphism `a' → b'`, is `[f]`. Substitute the
two equations; the reading is then the identity transport. -/
theorem stageHom_conj {q q' : Obj S} (k : I) {a b a' b' : (S.obj k).cat.Obj} (e₁ : a = a')
    (e₂ : b = b') (f : (S.obj k).cat.Hom a b) (h₁ : (leg S k).obj a = q)
    (h₂ : (leg S k).obj b = q') :
    stageHom S k (conj e₁ e₂ f) ((congrArg (leg S k).obj e₁).symm.trans h₁)
        ((congrArg (leg S k).obj e₂).symm.trans h₂)
      = stageHom S k f h₁ h₂ := by
  subst e₁
  subst e₂
  have h : arrOf S k (conj rfl rfl f) = arrOf S k f := congrArg (fun z => arrOf S k z) (conj_rfl f)
  exact Subtype.ext h

/-- Parallel morphisms of a stage that give the same morphism are equal at every stage past a
threshold (blueprint `lem:ext-colim-stage-hom` (3)): for a diagram `E` of globular extensions over a
directed set `I`, an index `k`, morphisms `f, f' : a → b` of `E_k`, and objects `q`, `q'` of `L_∞`
with `λ_k(a) = q`, `λ_k(b) = q'` and `[f] = [f']`, there is an index `n` such that
`F_{kM}(f) = F_{kM}(f')` for every `M` with `M ≥ n` and `M ≥ k`. The arrow classes `[k, f]` and
`[k, f']` agree at some `n`; push the agreement to `M` (`transition_arrowT_eq_of_eq`), and an
equation of arrow triples with the same endpoints is an equation of morphisms (blueprint
`lem:arrow-triple` (2)). -/
theorem stageHom_eq_eventually {q q' : Obj S} {k : I} {a b : (S.obj k).cat.Obj}
    {f f' : (S.obj k).cat.Hom a b} {h₁ : (leg S k).obj a = q} {h₂ : (leg S k).obj b = q'}
    (h : stageHom S k f h₁ h₂ = stageHom S k f' h₁ h₂) :
    ∃ n : I, ∀ (M : I), O.le n M → ∀ (hkM : O.le k M),
      (S.map (X := k) (Y := M) ⟨hkM⟩).functor.map f
        = (S.map (X := k) (Y := M) ⟨hkM⟩).functor.map f' := by
  obtain ⟨n, l, l', e⟩ := arrOfT_agree S (congrArg Subtype.val h)
  refine ⟨n, fun M hnM hkM => ?_⟩
  have e' : (transition S hkM).arrowT ⟨a, b, f⟩ = (transition S hkM).arrowT ⟨a, b, f'⟩ :=
    transition_arrowT_eq_of_eq S l l' hnM e
  exact ArrowT.hom_eq e'

/-! ### Normal forms -/

/-- Every morphism of the colimit category is given by a morphism of a stage (blueprint
`lem:ext-colim-normal-form` (1)): for a diagram `E` of globular extensions over a directed set `I`
and a morphism `α : q → q'` of `L_∞`, there are an index `k`, a morphism `f : a → b` of `E_k` and
equations `λ_k(a) = q` and `λ_k(b) = q'` with `α = [f]`. Take a representative `(k, (a, b, f))` of
the arrow class of `α`. The same fact, as an equation of arrow triples
`(q, q', α) = (λ_k)_*(a, b, f)`, is `exists_leg_arrowT` (blueprint `lem:ext-colim-stages` (2));
blueprint `rem:ext-colim-local` says why both are kept. -/
theorem exists_stageHom {q q' : Obj S} (α : (cat S).Hom q q') :
    ∃ (k : I) (a b : (S.obj k).cat.Obj) (f : (S.obj k).cat.Hom a b)
      (h₁ : (leg S k).obj a = q) (h₂ : (leg S k).obj b = q'), α = stageHom S k f h₁ h₂ := by
  obtain ⟨v, hs, ht⟩ := α
  obtain ⟨⟨k, ⟨a, b, f⟩⟩, rfl⟩ := Quotient.exists_rep v
  exact ⟨k, a, b, f, hs, ht, rfl⟩

/-- Normal forms (blueprint `lem:ext-colim-normal-form` (2)): for a diagram `E` of globular
extensions over a directed set `I`, indices `i`, `i'`, objects `x` of `E_i` and `y` of `E_{i'}`, and
a morphism `α : q → q'` of `L_∞` with `λ_i(x) = q` and `λ_{i'}(y) = q'`, there is an index `k` such
that for every `M` with `M ≥ k`, `M ≥ i` and `M ≥ i'`, some morphism `f : F_{iM}(x) → F_{i'M}(y)` of
`E_M` has `α = [f]`. Write `α = [f₀]` with `f₀ : a → b` a morphism of `E_{k₀}` (part 1). From
`λ_{k₀}(a) = λ_i(x)` there is `m₁` with `F_{k₀m₁}(a) = F_{im₁}(x)`, and similarly `m₂` for `b` and
`y`; let `k` be an upper bound of `m₁` and `m₂`. For `M ≥ k`, the endpoints of `F_{k₀M}(f₀)` are
`F_{iM}(x)` and `F_{i'M}(y)` (`transition_obj_eq_of_eq`). Then `[f₀] = [F_{k₀M}(f₀)]` (blueprint
`lem:ext-colim-stage-hom` (1)), and reading `F_{k₀M}(f₀)` between these objects does not change the
morphism it gives (blueprint `lem:ext-colim-stage-hom-leg` (2)). -/
theorem exists_normal {q q' : Obj S} (α : (cat S).Hom q q') {i i' : I}
    {x : (S.obj i).cat.Obj} {y : (S.obj i').cat.Obj} (hq : (leg S i).obj x = q)
    (hq' : (leg S i').obj y = q') :
    ∃ k : I, ∀ (M : I), O.le k M → ∀ (hi : O.le i M) (hi' : O.le i' M),
      ∃ f : (S.obj M).cat.Hom ((S.map (X := i) (Y := M) ⟨hi⟩).functor.obj x)
          ((S.map (X := i') (Y := M) ⟨hi'⟩).functor.obj y),
        α = stageHom S M f ((objOf_push S hi x).trans hq) ((objOf_push S hi' y).trans hq') := by
  -- Step 1 of the blueprint proof: a presentation `α = [f₀]` and the stages `m₁`, `m₂` at which its
  -- endpoints meet `x` and `y`; `k` is an upper bound of `m₁` and `m₂`.
  obtain ⟨k₀, a, b, f₀, h₁, h₂, rfl⟩ := exists_stageHom S α
  obtain ⟨m₁, l₁, l₁', e₁⟩ := objOf_agree S (h₁.trans hq.symm)
  obtain ⟨m₂, l₂, l₂', e₂⟩ := objOf_agree S (h₂.trans hq'.symm)
  obtain ⟨k, c₁, c₂⟩ := O.upper m₁ m₂
  refine ⟨k, fun M hkM hi hi' => ?_⟩
  -- Step 2: at `M ≥ k` the endpoints of `F_{k₀M}(f₀)` are `F_{iM}(x)` and `F_{i'M}(y)`.
  have d₁ : O.le m₁ M := O.le_trans c₁ hkM
  have d₂ : O.le m₂ M := O.le_trans c₂ hkM
  have h₀ : O.le k₀ M := O.le_trans l₁ d₁
  have ea : (transition S h₀).obj a = (transition S hi).obj x :=
    transition_obj_eq_of_eq S l₁ l₁' d₁ e₁
  have eb : (transition S h₀).obj b = (transition S hi').obj y :=
    transition_obj_eq_of_eq S l₂ l₂' d₂ e₂
  -- Step 3: `F_{k₀M}(f₀)` read between these objects is the normal form.
  refine ⟨conj ea eb ((transition S h₀).map f₀), ?_⟩
  refine (stageHom_push S h₀ f₀ h₁ h₂).trans ?_
  exact (stageHom_conj S M ea eb ((transition S h₀).map f₀) _ _).symm

end HomotopyHypothesis.Globular.ExtColim
