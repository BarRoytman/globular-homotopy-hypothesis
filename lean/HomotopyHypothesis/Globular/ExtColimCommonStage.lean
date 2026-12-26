import HomotopyHypothesis.Globular.ExtColimObjects

/-!
# The colimit of a diagram of globular extensions: composites at a common stage

This file formalizes the relation "composes" of arrow classes (blueprint `def:ext-colim-composes`)
and the presentations at a common stage (blueprint `lem:ext-colim-common-stage`), in the section
"Colimits of diagrams of globular extensions" (`sec:ext-colimits`). In the setting of the section
(`Globular/ExtColimObjects.lean`), `I` is a directed set and `E` a diagram of globular extensions
over `I`, with stages `E_i` and morphisms `F_{ij} : E_i → E_j`. An arrow class `γ` composes `α` then
`β` (`IsComp S α β γ`) when there are an index `k` and morphisms `f : a → b` and `g : b → c` of
`E_k` with `α = [k, f]`, `β = [k, g]` and `γ = [k, g ∘ f]`.

The three parts of blueprint `lem:ext-colim-common-stage` are `exists_common` (two arrow classes,
the target of the first being the source of the second, are presented by composable morphisms of one
stage), `exists_common₃` (the same for three) and `isComp_unique` (two arrow classes that compose
`α` then `β` are equal). The proofs are those of the blueprint; the substitution of an equation
between middle objects, which the blueprint proof mentions, is `exists_common_of_eq` and
`exists_common₃_of_eq`. With `exists_isComp`, `src_of_isComp` and `tgt_of_isComp` these lemmas make
the composite of the colimit category well defined (blueprint `def:ext-colim-category`, in
`Globular/ExtColimCategory.lean`). The lemmas named here other than the three parts have no
blueprint node of their own.

A morphism `F_{ij}` may identify objects, so two morphisms of the colimit category that can be
composed need not have representatives that can be composed at their own stages; their composite is
the class of the composite at a common stage (blueprint `rem:ext-colim-local`).

## Background

Recall from `Globular/ExtColimObjects.lean`, where the functor `S` is the diagram `E`, that `Arr S`
is the set of arrow classes; `objOf S i x` is the class `[i, x]` of an object `x` of `E_i`, and
`arrOf S i f` the class `[i, f]` of a morphism `f : a → b` of `E_i`; `src` and `tgt` send `[i, f]`
to `[i, a]` and `[i, b]`; and `transition S h` is the underlying functor of `F_{ij}`, for `h` the
proof of `i ≤ j`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular.ExtColim

open HomotopyHypothesis.CategoryTheory

variable {I : Type} {O : DirectedOrder I} (S : Functor O.cat extCat)

/-- An arrow class composes two others (blueprint `def:ext-colim-composes`): for a diagram `E` of
globular extensions over a directed set `I` and arrow classes `α`, `β`, `γ`, the class `γ` composes
`α` then `β` if there are an index `k` and morphisms `f : a → b` and `g : b → c` of `E_k` with
`α = [k, f]`, `β = [k, g]` and `γ = [k, g ∘ f]`. -/
def IsComp (α β γ : Arr S) : Prop :=
  ∃ (k : I) (a b c : (S.obj k).cat.Obj) (f : (S.obj k).cat.Hom a b)
    (g : (S.obj k).cat.Hom b c),
    α = arrOf S k f ∧ β = arrOf S k g ∧ γ = arrOf S k ((S.obj k).cat.comp g f)

/-- Two morphisms of one stage whose middle objects are equal are presented with one middle object
(no blueprint node of its own; the substitution step in the proof of blueprint
`lem:ext-colim-common-stage` (1)): for an index `k` and morphisms `f : a → b` and `g : b' → c` of
`E_k` with `b = b'`, there are morphisms `f₀ : a₀ → b₀` and `g₀ : b₀ → c₀` of `E_k` with
`[k, f] = [k, f₀]` and `[k, g] = [k, g₀]`. -/
theorem exists_common_of_eq (k : I) {a b b' c : (S.obj k).cat.Obj}
    (f : (S.obj k).cat.Hom a b) (g : (S.obj k).cat.Hom b' c) (e : b = b') :
    ∃ (a₀ b₀ c₀ : (S.obj k).cat.Obj) (f₀ : (S.obj k).cat.Hom a₀ b₀)
      (g₀ : (S.obj k).cat.Hom b₀ c₀), arrOf S k f = arrOf S k f₀ ∧ arrOf S k g = arrOf S k g₀ := by
  subst e
  exact ⟨a, b, c, f, g, rfl, rfl⟩

/-- Presentations at a common stage, for two arrow classes (blueprint `lem:ext-colim-common-stage`
(1)): for a diagram `E` of globular extensions over a directed set `I` and arrow classes `α`, `β`
with `t_∞(α) = s_∞(β)`, there are an index `k` and morphisms `f : a → b` and `g : b → c` of `E_k`
with `α = [k, f]` and `β = [k, g]`. -/
theorem exists_common (α β : Arr S) (hαβ : tgt S α = src S β) :
    ∃ (k : I) (a b c : (S.obj k).cat.Obj) (f : (S.obj k).cat.Hom a b)
      (g : (S.obj k).cat.Hom b c), α = arrOf S k f ∧ β = arrOf S k g := by
  obtain ⟨⟨i, ⟨a, b, f⟩⟩, rfl⟩ := Quotient.exists_rep α
  obtain ⟨⟨j, ⟨b', c, g⟩⟩, rfl⟩ := Quotient.exists_rep β
  have hb : objOf S i b = objOf S j b' := hαβ
  obtain ⟨k, h₁, h₂, e⟩ := objOf_agree S hb
  obtain ⟨a₀, b₀, c₀, f₀, g₀, hf, hg⟩ :=
    exists_common_of_eq S k ((transition S h₁).map f) ((transition S h₂).map g) e
  have hα : arrOf S i f = arrOf S k f₀ := (arrOfT_push S h₁ ⟨a, b, f⟩).symm.trans hf
  have hβ : arrOf S j g = arrOf S k g₀ := (arrOfT_push S h₂ ⟨b', c, g⟩).symm.trans hg
  exact ⟨k, a₀, b₀, c₀, f₀, g₀, hα, hβ⟩

/-- Three morphisms of one stage whose junction objects are equal are presented with the same
junction objects (no blueprint node of its own; the substitution step in the proof of blueprint
`lem:ext-colim-common-stage` (2)): for an index `k` and morphisms `f : a → b`, `g : b → c` and
`h : c' → d` of `E_k` with `c = c'`, there are morphisms `f₀ : a₀ → b₀`, `g₀ : b₀ → c₀` and
`h₀ : c₀ → d₀` of `E_k` with `[k, f] = [k, f₀]`, `[k, g] = [k, g₀]` and `[k, h] = [k, h₀]`. -/
theorem exists_common₃_of_eq (k : I) {a b c c' d : (S.obj k).cat.Obj}
    (f : (S.obj k).cat.Hom a b) (g : (S.obj k).cat.Hom b c) (h : (S.obj k).cat.Hom c' d)
    (e : c = c') :
    ∃ (a₀ b₀ c₀ d₀ : (S.obj k).cat.Obj) (f₀ : (S.obj k).cat.Hom a₀ b₀)
      (g₀ : (S.obj k).cat.Hom b₀ c₀) (h₀ : (S.obj k).cat.Hom c₀ d₀),
      arrOf S k f = arrOf S k f₀ ∧ arrOf S k g = arrOf S k g₀ ∧ arrOf S k h = arrOf S k h₀ := by
  subst e
  exact ⟨a, b, c, d, f, g, h, rfl, rfl, rfl⟩

/-- Presentations at a common stage, for three arrow classes (blueprint `lem:ext-colim-common-stage`
(2)): for a diagram `E` of globular extensions over a directed set `I` and arrow classes `α`, `β`,
`γ` with `t_∞(α) = s_∞(β)` and `t_∞(β) = s_∞(γ)`, there are an index `k` and morphisms `f : a → b`,
`g : b → c` and `h : c → d` of `E_k` with `α = [k, f]`, `β = [k, g]` and `γ = [k, h]`. -/
theorem exists_common₃ (α β γ : Arr S) (hαβ : tgt S α = src S β) (hβγ : tgt S β = src S γ) :
    ∃ (k : I) (a b c d : (S.obj k).cat.Obj) (f : (S.obj k).cat.Hom a b)
      (g : (S.obj k).cat.Hom b c) (h : (S.obj k).cat.Hom c d),
      α = arrOf S k f ∧ β = arrOf S k g ∧ γ = arrOf S k h := by
  obtain ⟨k₁, a₁, b₁, c₁, f₁, g₁, hf₁, hg₁⟩ := exists_common S α β hαβ
  obtain ⟨k₂, b₂, c₂, d₂, g₂, h₂, hg₂, hh₂⟩ := exists_common S β γ hβγ
  obtain ⟨m, l₁, l₂, e⟩ := arrOfT_agree S (hg₁.symm.trans hg₂)
  have ec : (transition S l₁).obj c₁ = (transition S l₂).obj c₂ := congrArg (fun s => s.2.1) e
  obtain ⟨a₀, b₀, c₀, d₀, f₀, g₀, h₀, ef, eg, eh⟩ :=
    exists_common₃_of_eq S m ((transition S l₁).map f₁) ((transition S l₁).map g₁)
      ((transition S l₂).map h₂) ec
  have pf : arrOf S k₁ f₁ = arrOf S m f₀ := (arrOfT_push S l₁ ⟨a₁, b₁, f₁⟩).symm.trans ef
  have pg : arrOf S k₁ g₁ = arrOf S m g₀ := (arrOfT_push S l₁ ⟨b₁, c₁, g₁⟩).symm.trans eg
  have ph : arrOf S k₂ h₂ = arrOf S m h₀ := (arrOfT_push S l₂ ⟨c₂, d₂, h₂⟩).symm.trans eh
  exact ⟨m, a₀, b₀, c₀, d₀, f₀, g₀, h₀, hf₁.trans pf, hg₁.trans pg, hh₂.trans ph⟩

/-- The composite at a common stage is unique (blueprint `lem:ext-colim-common-stage` (3)): for a
diagram `E` of globular extensions over a directed set `I` and arrow classes `α`, `β`, `γ`, `γ'`
such that `γ` and `γ'` both compose `α` then `β`, `γ = γ'`. -/
theorem isComp_unique {α β γ γ' : Arr S} (h : IsComp S α β γ) (h' : IsComp S α β γ') :
    γ = γ' := by
  obtain ⟨k, a, b, c, f, g, rfl, rfl, rfl⟩ := h
  obtain ⟨k', a', b', c', f', g', hf, hg, rfl⟩ := h'
  -- As in the blueprint proof: push both agreements to an upper bound `m` of `m₁` and `m₂`.
  obtain ⟨m₁, h₁, h₁', e₁⟩ := arrOfT_agree S hf
  obtain ⟨m₂, h₂, h₂', e₂⟩ := arrOfT_agree S hg
  obtain ⟨m, hm₁, hm₂⟩ := O.upper m₁ m₂
  let P := transition S (O.le_trans h₁ hm₁)
  let P' := transition S (O.le_trans h₁' hm₁)
  have ef : P.arrowT ⟨a, b, f⟩ = P'.arrowT ⟨a', b', f'⟩ :=
    transition_arrowT_eq_of_eq S h₁ h₁' hm₁ e₁
  have eg : P.arrowT ⟨b, c, g⟩ = P'.arrowT ⟨b', c', g'⟩ :=
    transition_arrowT_eq_of_eq S h₂ h₂' hm₂ e₂
  -- The pushed composites are equal arrow triples of `E_m` (blueprint `lem:arrow-triple` (1)),
  -- since `F_{km}` and `F_{k'm}` preserve composites.
  have ecomp : (⟨P.obj a, P.obj c, (S.obj m).cat.comp (P.map g) (P.map f)⟩ : ArrowT (S.obj m).cat)
      = ⟨P'.obj a', P'.obj c', (S.obj m).cat.comp (P'.map g') (P'.map f')⟩ :=
    ArrowT.comp_congr ef eg
  have hP : P.arrowT ⟨a, c, (S.obj k).cat.comp g f⟩
      = ⟨P.obj a, P.obj c, (S.obj m).cat.comp (P.map g) (P.map f)⟩ :=
    congrArg (fun z => (⟨P.obj a, P.obj c, z⟩ : ArrowT (S.obj m).cat)) (P.map_comp g f)
  have hP' : P'.arrowT ⟨a', c', (S.obj k').cat.comp g' f'⟩
      = ⟨P'.obj a', P'.obj c', (S.obj m).cat.comp (P'.map g') (P'.map f')⟩ :=
    congrArg (fun z => (⟨P'.obj a', P'.obj c', z⟩ : ArrowT (S.obj m).cat)) (P'.map_comp g' f')
  have hm : P.arrowT ⟨a, c, (S.obj k).cat.comp g f⟩
      = P'.arrowT ⟨a', c', (S.obj k').cat.comp g' f'⟩ :=
    hP.trans (ecomp.trans hP'.symm)
  -- Both classes are the class at `m` of the pushed composite (blueprint `lem:ext-colim-push`).
  refine (arrOfT_push S (O.le_trans h₁ hm₁) _).symm.trans ?_
  refine (congrArg (arrOfT S m) hm).trans ?_
  exact arrOfT_push S (O.le_trans h₁' hm₁) _

/-- Arrow classes `α`, `β` with `t_∞(α) = s_∞(β)` have a composite: some arrow class composes `α`
then `β`, namely `[k, g ∘ f]` for a presentation of `α` and `β` at one stage `k` (no blueprint node
of its own; the first step of the proof of blueprint `def:ext-colim-category`). -/
theorem exists_isComp (α β : Arr S) (hαβ : tgt S α = src S β) : ∃ γ, IsComp S α β γ := by
  obtain ⟨k, a, b, c, f, g, hf, hg⟩ := exists_common S α β hαβ
  exact ⟨arrOf S k ((S.obj k).cat.comp g f), k, a, b, c, f, g, hf, hg, rfl⟩

/-- If `γ` composes `α` then `β`, then `s_∞(γ) = s_∞(α)`; both are `[k, a]` for a presentation
`f : a → b`, `g : b → c` at `k` (no blueprint node of its own; used in blueprint
`def:ext-colim-category`). -/
theorem src_of_isComp {α β γ : Arr S} (h : IsComp S α β γ) : src S γ = src S α := by
  obtain ⟨k, a, b, c, f, g, rfl, rfl, rfl⟩ := h
  rfl

/-- If `γ` composes `α` then `β`, then `t_∞(γ) = t_∞(β)`; both are `[k, c]` for a presentation
`f : a → b`, `g : b → c` at `k` (no blueprint node of its own; used in blueprint
`def:ext-colim-category`). -/
theorem tgt_of_isComp {α β γ : Arr S} (h : IsComp S α β γ) : tgt S γ = tgt S β := by
  obtain ⟨k, a, b, c, f, g, rfl, rfl, rfl⟩ := h
  rfl

end HomotopyHypothesis.Globular.ExtColim
