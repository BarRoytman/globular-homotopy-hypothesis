import HomotopyHypothesis.Globular.ExtColimCategory

/-!
# The colimit of a diagram of globular extensions: the universal property among small categories

This file formalizes blueprint `lem:ext-colim-stages` and `lem:ext-colim-universal` of the section
"Colimits of diagrams of globular extensions" (`sec:ext-colimits`). In the setting of the section
(`Globular/ExtColimObjects.lean`), `I` is a directed set and `E` a diagram of globular extensions
over `I`, with stages `E_i` and morphisms `F_{ij} : E_i → E_j`; `L_∞` is the colimit category and
`λ_i : E_i → L_∞` are its legs (`Globular/ExtColimCategory.lean`).

Every object of `L_∞` is `λ_k(a)` for some index `k` and some object `a` of `E_k`
(`exists_leg_obj`). For every morphism `α : q → q'` of `L_∞` there are an index `k` and a morphism
`f : a → b` of `E_k` with `λ_k(a) = q`, `λ_k(b) = q'` and `λ_k(f) = α`; the three equations are
stated as one equation of arrow triples, `(q, q', α) = (λ_k)_*(a, b, f)`, since the third is
meaningful only once the first two hold (`exists_leg_arrowT`, blueprint `rem:arrow-triples`).

Let `D` be a small category and `μ_i : E_i → D` functors with `μ_j ∘ F_{ij} = μ_i` for all `i ≤ j`.
Then exactly one functor `u : L_∞ → D` has `u ∘ λ_i = μ_i` for every `i` (`exists_unique_desc`). The
proof is that of the blueprint. The functor `u` (`desc`) is defined on representatives:
`u[i, x] = μ_i(x)` on objects (`descObj`, Step 1), and `[i, t] ↦ (μ_i)_*(t)` from arrow classes to
arrow triples of `D` (`descArr`, Step 2). On a morphism `α : q → q'`, `u(α)` is the morphism of the
arrow triple assigned to its class, read as a morphism `u(q) → u(q')` through the equations of the
endpoints of that triple (`descMap`, Step 3). Functoriality (Step 4) and `u ∘ λ_i = μ_i`
(`desc_leg`, Step 5) follow. Uniqueness compares arrow triples, so no transport morphism enters it
(`desc_unique`). The declarations other than `exists_leg_obj`, `exists_leg_arrowT` and
`exists_unique_desc` have no blueprint node of their own.

## Background

Recall from `Globular/ExtColimObjects.lean` and `Globular/ExtColimCategory.lean`, where the functor
`S` is the diagram `E`, that `Obj S` and `Arr S` are the sets of object classes and of arrow
classes; `objOf S i x` is the class `[i, x]` of an object `x` of `E_i`, `arrOfT S i t` the class
`[i, t]` of an arrow triple `t` of `E_i`, and `arrOf S i f` the class `[i, f]` of a morphism `f` of
`E_i`; `src` and `tgt` are the source and the target of an arrow class; `transition S h` is the
underlying functor of `F_{ij}`, for `h` the proof of `i ≤ j`; `cat S` is the category `L_∞`, whose
morphisms `q → q'` (`Hom S q q'`) are the arrow classes `α.val` with source `q` and target `q'`; and
`leg S i` is the leg `λ_i`. Recall from `Prerequisites/ArrowTriples.lean` that an arrow triple of a
small category `C` (`ArrowT C`, blueprint `def:arrow-triple`) is a triple `(a, b, f)` of objects
`a`, `b` and a morphism `f : a → b`, written `⟨a, b, f⟩`, and that a functor `G` acts on arrow
triples by `G_*(a, b, f) = (G(a), G(b), G(f))` (`G.arrowT`). Recall from `Prerequisites/Iso.lean`
that for equations `e₁ : a = a'` and `e₂ : b = b'` of objects and a morphism `u : a → b`,
`conj e₁ e₂ u : a' → b'` is `u` read through the two equations, the composite of `u` with the
transport morphisms of `e₁` and `e₂` (blueprint `rem:transport`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular.ExtColim

open HomotopyHypothesis.CategoryTheory

variable {I : Type} {O : DirectedOrder I} (S : Functor O.cat extCat)

/-! ### Objects and morphisms come from stages -/

/-- Objects of the colimit category come from stages (blueprint `lem:ext-colim-stages` (1)): for a
diagram `E` of globular extensions over a directed set `I` and an object `q` of `L_∞`, there are an
index `k` and an object `a` of `E_k` with `λ_k(a) = q`. -/
theorem exists_leg_obj (q : Obj S) : ∃ (k : I) (a : (S.obj k).cat.Obj), (leg S k).obj a = q := by
  obtain ⟨⟨k, a⟩, rfl⟩ := Quotient.exists_rep q
  exact ⟨k, a, rfl⟩

/-- Morphisms of the colimit category come from stages (blueprint `lem:ext-colim-stages` (2)): for a
diagram `E` of globular extensions over a directed set `I` and a morphism `α : q → q'` of `L_∞`,
there are an index `k` and a morphism `f : a → b` of `E_k` with `(q, q', α) = (λ_k)_*(a, b, f)` as
arrow triples of `L_∞`, that is, with `λ_k(a) = q`, `λ_k(b) = q'` and `λ_k(f) = α`. The same fact,
with `α` the morphism `[f]` given by `f`, is `exists_stageHom` (blueprint
`lem:ext-colim-normal-form` (1)); blueprint `rem:ext-colim-local` says why both are kept. -/
theorem exists_leg_arrowT {q q' : Obj S} (α : Hom S q q') :
    ∃ (k : I) (a b : (S.obj k).cat.Obj) (f : (S.obj k).cat.Hom a b),
      (⟨q, q', α⟩ : ArrowT (cat S)) = (leg S k).arrowT ⟨a, b, f⟩ := by
  obtain ⟨v, hs, ht⟩ := α
  obtain ⟨⟨k, ⟨a, b, f⟩⟩, rfl⟩ := Quotient.exists_rep v
  have hs' : objOf S k a = q := hs
  have ht' : objOf S k b = q' := ht
  subst hs'
  subst ht'
  exact ⟨k, a, b, f, rfl⟩

/-! ### The universal property among small categories -/

section Universal

variable (D : SmallCategory) (μ : (i : I) → Functor (S.obj i).cat D)
  (hμ : ∀ {i j : I} (h : O.le i j), Functor.comp (μ j) (S.map (X := i) (Y := j) ⟨h⟩).functor = μ i)

/-- The functor `u` on objects (Step 1 of the proof of blueprint `lem:ext-colim-universal`): for a
diagram `E` of globular extensions over a directed set `I`, a small category `D` and functors
`μ_i : E_i → D` with `μ_j ∘ F_{ij} = μ_i` for all `i ≤ j`, the map from the objects of `L_∞` to
those of `D` with `u[i, x] = μ_i(x)`. It is well defined: if `F_{ik}(x) = F_{jk}(y)`, then
`μ_i(x) = μ_k(F_{ik}(x)) = μ_k(F_{jk}(y)) = μ_j(y)`. -/
def descObj : Obj S → D.Obj :=
  Quotient.lift (fun u => (μ u.1).obj u.2) (fun u w h => by
    obtain ⟨k, h₁, h₂, e⟩ := h
    have e₁ : (μ u.1).obj u.2 = (μ k).obj ((transition S h₁).obj u.2) :=
      (Functor.obj_eq_of_eq (hμ h₁) u.2).symm
    have e₂ : (μ k).obj ((transition S h₁).obj u.2) = (μ k).obj ((transition S h₂).obj w.2) :=
      congrArg (μ k).obj e
    have e₃ : (μ k).obj ((transition S h₂).obj w.2) = (μ w.1).obj w.2 :=
      Functor.obj_eq_of_eq (hμ h₂) w.2
    exact e₁.trans (e₂.trans e₃))

/-- `u[i, x] = μ_i(x)` for an object `x` of `E_i` (unfolding equation of `descObj`; no blueprint
node of its own). -/
theorem descObj_objOf (i : I) (x : (S.obj i).cat.Obj) :
    descObj S D μ hμ (objOf S i x) = (μ i).obj x := rfl

/-- The functor `u` on arrow classes, into arrow triples (Step 2 of the proof of blueprint
`lem:ext-colim-universal`): for a diagram `E` of globular extensions over a directed set `I`, a
small category `D` and functors `μ_i : E_i → D` with `μ_j ∘ F_{ij} = μ_i` for all `i ≤ j`, the map
from the arrow classes to the arrow triples of `D` with `[i, t] ↦ (μ_i)_*(t)`. It is well defined:
if `(F_{ik})_*(t) = (F_{jk})_*(t')`, then
`(μ_i)_*(t) = (μ_k)_*((F_{ik})_*(t)) = (μ_k)_*((F_{jk})_*(t')) = (μ_j)_*(t')`. -/
def descArr : Arr S → ArrowT D :=
  Quotient.lift (fun u => (μ u.1).arrowT u.2) (fun u w h => by
    obtain ⟨k, h₁, h₂, e⟩ := h
    have e₁ : (μ u.1).arrowT u.2 = (μ k).arrowT ((transition S h₁).arrowT u.2) :=
      (congrArg (fun G => Functor.arrowT G u.2) (hμ h₁)).symm
    have e₂ : (μ k).arrowT ((transition S h₁).arrowT u.2)
        = (μ k).arrowT ((transition S h₂).arrowT w.2) :=
      congrArg (μ k).arrowT e
    have e₃ : (μ k).arrowT ((transition S h₂).arrowT w.2) = (μ w.1).arrowT w.2 :=
      congrArg (fun G => Functor.arrowT G w.2) (hμ h₂)
    exact e₁.trans (e₂.trans e₃))

/-- The arrow class `[i, t]` is sent to `(μ_i)_*(t)` (unfolding equation of `descArr`; no blueprint
node of its own). -/
theorem descArr_arrOfT (i : I) (t : ArrowT (S.obj i).cat) :
    descArr S D μ hμ (arrOfT S i t) = (μ i).arrowT t := rfl

/-- The first entry of the arrow triple assigned to an arrow class `α` is `u(s_∞(α))`; on a
representative `[i, (a, b, f)]` both are `μ_i(a)` (Step 2 of the proof of blueprint
`lem:ext-colim-universal`; no node of its own). -/
theorem descArr_fst (α : Arr S) : (descArr S D μ hμ α).1 = descObj S D μ hμ (src S α) := by
  obtain ⟨u, rfl⟩ := Quotient.exists_rep α
  rfl

/-- The second entry of the arrow triple assigned to an arrow class `α` is `u(t_∞(α))`; on a
representative `[i, (a, b, f)]` both are `μ_i(b)` (Step 2 of the proof of blueprint
`lem:ext-colim-universal`; no node of its own). -/
theorem descArr_snd (α : Arr S) : (descArr S D μ hμ α).2.1 = descObj S D μ hμ (tgt S α) := by
  obtain ⟨u, rfl⟩ := Quotient.exists_rep α
  rfl

/-- The functor `u` on morphisms (Step 3 of the proof of blueprint `lem:ext-colim-universal`): for a
diagram `E` of globular extensions over a directed set `I`, a small category `D` and functors
`μ_i : E_i → D` with `μ_j ∘ F_{ij} = μ_i` for all `i ≤ j`, and a morphism `α : q → q'` of `L_∞`, the
morphism `u(α) : u(q) → u(q')` of `D` that is the morphism of the arrow triple assigned to the class
of `α`, read through the equations of the endpoints of that triple with `u(q)` and `u(q')`. -/
def descMap {q q' : Obj S} (α : Hom S q q') : D.Hom (descObj S D μ hμ q) (descObj S D μ hμ q') :=
  have e₁ : (descArr S D μ hμ α.val).1 = descObj S D μ hμ q :=
    (descArr_fst S D μ hμ α.val).trans (congrArg (descObj S D μ hμ) α.property.1)
  have e₂ : (descArr S D μ hμ α.val).2.1 = descObj S D μ hμ q' :=
    (descArr_snd S D μ hμ α.val).trans (congrArg (descObj S D μ hμ) α.property.2)
  conj e₁ e₂ (descArr S D μ hμ α.val).2.2

/-- The functor `u` on a morphism presented at a stage (no blueprint node of its own): for a diagram
`E` of globular extensions over a directed set `I`, a small category `D` and functors
`μ_i : E_i → D` with `μ_j ∘ F_{ij} = μ_i` for all `i ≤ j`, and a morphism `α : q → q'` of `L_∞`
whose class is `[k, f]` for a morphism `f : a → b` of `E_k`, `u(α)` is `μ_k(f)` read through the
equations `μ_k(a) = u(q)` and `μ_k(b) = u(q')`. These equations are formed in the statement from
`hα` and the endpoints of `α`: the source and the target of `[k, f]` are `[k, a] = q` and
`[k, b] = q'`, and `u[k, a] = μ_k(a)`, `u[k, b] = μ_k(b)` by definition. -/
theorem descMap_eq {q q' : Obj S} (α : Hom S q q') (k : I) {a b : (S.obj k).cat.Obj}
    (f : (S.obj k).cat.Hom a b) (hα : α.val = arrOf S k f) :
    descMap S D μ hμ α = conj
      (congrArg (descObj S D μ hμ) ((congrArg (src S) hα).symm.trans α.property.1))
      (congrArg (descObj S D μ hμ) ((congrArg (tgt S) hα).symm.trans α.property.2))
      ((μ k).map f) := by
  obtain ⟨v, hv⟩ := α
  have hα' : v = arrOf S k f := hα
  subst hα'
  rfl

/-- The functor `u : L_∞ → D` of blueprint `lem:ext-colim-universal`, existence: for a diagram `E`
of globular extensions over a directed set `I`, a small category `D` and functors `μ_i : E_i → D`
with `μ_j ∘ F_{ij} = μ_i` for all `i ≤ j`, the functor with `u[i, x] = μ_i(x)` on objects and `u(α)`
the morphism of the arrow triple assigned to the class of `α`, read between `u(q)` and `u(q')`.
Identities: the identity of `[k, x]` is `[k, id_x]`, sent to `μ_k(id_x)`, an identity. Composites
(Step 4 of the blueprint proof): the two morphisms are presented at one stage `k` (blueprint
`lem:ext-colim-common-stage` (1)), where `u` is `μ_k` read through the same equations, and transport
morphisms commute with composition. -/
noncomputable def desc : Functor (cat S) D where
  obj := descObj S D μ hμ
  map := descMap S D μ hμ
  map_id q := by
    obtain ⟨⟨k, x⟩, rfl⟩ := Quotient.exists_rep q
    have e : (μ k).obj x = descObj S D μ hμ (objOf S k x) := (descObj_objOf S D μ hμ k x).symm
    have h₁ : descMap S D μ hμ (idHom S (objOf S k x))
        = conj e e ((μ k).map ((S.obj k).cat.id x)) :=
      descMap_eq S D μ hμ (idHom S (objOf S k x)) k ((S.obj k).cat.id x) (idHom_val S rfl)
    have h₂ : conj e e ((μ k).map ((S.obj k).cat.id x)) = conj e e (D.id ((μ k).obj x)) :=
      congrArg (conj e e) ((μ k).map_id x)
    exact h₁.trans (h₂.trans (conj_id e))
  map_comp {q q' q''} g f := by
    obtain ⟨k, a, b, c, f₀, g₀, hf, hg⟩ := exists_common S f.val g.val (tgt_eq_src S g f)
    have ha : objOf S k a = q := (congrArg (src S) hf).symm.trans f.property.1
    have hb : objOf S k b = q' := (congrArg (tgt S) hf).symm.trans f.property.2
    have hc : objOf S k c = q'' := (congrArg (tgt S) hg).symm.trans g.property.2
    have ea : (μ k).obj a = descObj S D μ hμ q := congrArg (descObj S D μ hμ) ha
    have eb : (μ k).obj b = descObj S D μ hμ q' := congrArg (descObj S D μ hμ) hb
    have ec : (μ k).obj c = descObj S D μ hμ q'' := congrArg (descObj S D μ hμ) hc
    have hgf : (compHom S g f).val = arrOf S k ((S.obj k).cat.comp g₀ f₀) :=
      compHom_val S ⟨k, a, b, c, f₀, g₀, hf, hg, rfl⟩
    have d₁ : descMap S D μ hμ (compHom S g f)
        = conj ea ec ((μ k).map ((S.obj k).cat.comp g₀ f₀)) :=
      descMap_eq S D μ hμ (compHom S g f) k _ hgf
    have d₂ : descMap S D μ hμ g = conj eb ec ((μ k).map g₀) :=
      descMap_eq S D μ hμ g k g₀ hg
    have d₃ : descMap S D μ hμ f = conj ea eb ((μ k).map f₀) :=
      descMap_eq S D μ hμ f k f₀ hf
    show descMap S D μ hμ (compHom S g f) = D.comp (descMap S D μ hμ g) (descMap S D μ hμ f)
    rw [d₁, d₂, d₃, (μ k).map_comp g₀ f₀]
    exact (conj_comp ea eb ec ((μ k).map g₀) ((μ k).map f₀)).symm

/-- `u(q)` is `descObj S D μ hμ q` (unfolding equation; no blueprint node of its own). -/
theorem desc_obj (q : Obj S) : (desc S D μ hμ).obj q = descObj S D μ hμ q := rfl

/-- `u(α)` is `descMap S D μ hμ α` (unfolding equation; no blueprint node of its own). -/
theorem desc_map {q q' : Obj S} (α : Hom S q q') :
    (desc S D μ hμ).map α = descMap S D μ hμ α := rfl

/-- The functor `u` extends the given functors (Step 5 of the proof of blueprint
`lem:ext-colim-universal`): for a diagram `E` of globular extensions over a directed set `I`, a
small category `D` and functors `μ_i : E_i → D` with `μ_j ∘ F_{ij} = μ_i` for all `i ≤ j`, and an
index `i`, `u ∘ λ_i = μ_i`. On objects this holds by definition; on a morphism `f`, `u[i, f]` is
`μ_i(f)` read through two equations that hold by definition, which is `μ_i(f)` itself. -/
theorem desc_leg (i : I) : Functor.comp (desc S D μ hμ) (leg S i) = μ i := by
  have hobj : (Functor.comp (desc S D μ hμ) (leg S i)).obj = (μ i).obj :=
    funext fun x => descObj_objOf S D μ hμ i x
  refine Functor.ext _ _ hobj ?_
  intro a b f
  have h : (Functor.comp (desc S D μ hμ) (leg S i)).map f = (μ i).map f :=
    conj_rfl ((μ i).map f)
  exact heq_of_eq h

/-- The functor `u` is unique (the uniqueness half of the proof of blueprint
`lem:ext-colim-universal`): for a diagram `E` of globular extensions over a directed set `I`, a
small category `D` and functors `μ_i : E_i → D` with `μ_j ∘ F_{ij} = μ_i` for all `i ≤ j`, and a
functor `G : L_∞ → D` with `G ∘ λ_i = μ_i` for every `i`, `G = u`. Every arrow triple of `L_∞` is
`(λ_k)_*(a, b, f)` for a morphism `f` of a stage (blueprint `lem:ext-colim-stages` (2)), and there
`G` and `u` both take the value `(μ_k)_*(a, b, f)`; functors that agree on all arrow triples are
equal (blueprint `lem:arrow-triple-functor-ext`). -/
theorem desc_unique (G : Functor (cat S) D) (hG : ∀ i : I, Functor.comp G (leg S i) = μ i) :
    G = desc S D μ hμ := by
  refine Functor.ext_arrowT G (desc S D μ hμ) ?_
  intro q q' α
  obtain ⟨k, a, b, f, hrep⟩ := exists_leg_arrowT S α
  have hG₁ : G.arrowT ⟨q, q', α⟩ = (Functor.comp G (leg S k)).arrowT ⟨a, b, f⟩ :=
    congrArg G.arrowT hrep
  have hG₂ : (Functor.comp G (leg S k)).arrowT ⟨a, b, f⟩ = (μ k).arrowT ⟨a, b, f⟩ :=
    congrArg (fun H => Functor.arrowT H ⟨a, b, f⟩) (hG k)
  have hD₁ : (desc S D μ hμ).arrowT ⟨q, q', α⟩
      = (Functor.comp (desc S D μ hμ) (leg S k)).arrowT ⟨a, b, f⟩ :=
    congrArg (desc S D μ hμ).arrowT hrep
  have hD₂ : (Functor.comp (desc S D μ hμ) (leg S k)).arrowT ⟨a, b, f⟩
      = (μ k).arrowT ⟨a, b, f⟩ :=
    congrArg (fun H => Functor.arrowT H ⟨a, b, f⟩) (desc_leg S D μ hμ k)
  exact hG₁.trans (hG₂.trans (hD₂.symm.trans hD₁.symm))

include hμ in
/-- The universal property among small categories (blueprint `lem:ext-colim-universal`): for a
diagram `E` of globular extensions over a directed set `I`, a small category `D` and functors
`μ_i : E_i → D` with `μ_j ∘ F_{ij} = μ_i` for all `i ≤ j`, there is exactly one functor
`u : L_∞ → D` with `u ∘ λ_i = μ_i` for every `i`. -/
theorem exists_unique_desc :
    ∃ u : Functor (cat S) D, (∀ i : I, Functor.comp u (leg S i) = μ i) ∧
      ∀ u' : Functor (cat S) D, (∀ i : I, Functor.comp u' (leg S i) = μ i) → u' = u :=
  ⟨desc S D μ hμ, desc_leg S D μ hμ, fun u' hu' => desc_unique S D μ hμ u' hu'⟩

end Universal

end HomotopyHypothesis.Globular.ExtColim
