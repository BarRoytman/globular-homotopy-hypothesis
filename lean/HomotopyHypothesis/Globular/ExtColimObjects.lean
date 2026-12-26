import HomotopyHypothesis.Prerequisites.ArrowTriples
import HomotopyHypothesis.Prerequisites.Directed
import HomotopyHypothesis.Globular.Extension

/-!
# The colimit of a diagram of globular extensions: object classes and arrow classes

This file begins the construction of the colimit of the underlying categories of a diagram of
globular extensions, in the blueprint section "Colimits of diagrams of globular extensions"
(`sec:ext-colimits`): object classes and arrow classes (blueprint `def:ext-colim-objects`), their
sources and targets (blueprint `def:ext-colim-endpoints`), and the law of the classes (blueprint
`lem:ext-colim-push`).

The standing hypotheses of the section: `I` is a directed set and `E` a diagram of globular
extensions over `I`, with stages `E_i` for `i ∈ I` and morphisms of globular extensions
`F_{ij} : E_i → E_j` for `i ≤ j`, with `F_{ii}` the identity and `F_{jk} ∘ F_{ij} = F_{ik}`. In Lean
the diagram is a functor `S` from the category of `I` to the category of globular extensions. The
underlying functor of `F_{ij}` is `transition S h`, for `h` the proof of `i ≤ j`, and the two laws
hold for it (`transition_refl`, `transition_trans`).

The object classes `Ob_∞` (`Obj S`) are the classes `[i, x]` (`objOf S i x`) of pairs of an index
`i` and an object `x` of `E_i`, two pairs `(i, x)` and `(j, y)` being identified when
`F_{ik}(x) = F_{jk}(y)` for some `k` with `i ≤ k` and `j ≤ k`. The arrow classes `Ar_∞` (`Arr S`)
are the classes `[i, t]` (`arrOfT S i t`) of pairs of an index and an arrow triple of the stage
there, under the same identification for the action of the `F_{ij}` on arrow triples; `[i, f]`
(`arrOf S i f`) is the class of the arrow triple `(a, b, f)` of a morphism `f : a → b`. The source
and the target of `[i, f]` are `[i, a]` and `[i, b]` (`src`, `tgt`). The law of the classes is
`[j, F_{ij}(x)] = [i, x]` for `i ≤ j` (`objOf_push`), and the same for arrow triples
(`arrOfT_push`).

Several lemmas have no blueprint node of their own: the laws of the transition functors, the
persistence of an agreement at a stage to every later stage (`transition_obj_eq_of_eq`,
`transition_arrowT_eq_of_eq`), which factors a step used in the proofs of blueprint
`lem:ext-colim-common-stage`, `lem:ext-colim-stage-hom` and `lem:ext-colim-normal-form`, the
agreement of representatives of equal classes (`objOf_agree`, `arrOfT_agree`), and the presentation
of every arrow class by a morphism of a stage (`exists_arrOf`).

The construction is local to the section (blueprint `rem:ext-colim-local`): later sections and
chapters use only `thm:ext-colimit-exists`, `thm:ext-colimit-underlying` and
`thm:chain-ext-colimit`, which state universal properties. Its names are in the namespace
`HomotopyHypothesis.Globular.ExtColim`. It continues in `Globular/ExtColimCommonStage.lean`
(composites at a common stage), `Globular/ExtColimCategory.lean` (the colimit category, its legs and
their cocone), `Globular/ExtColimUniversal.lean` (its objects and morphisms come from stages; its
universal property among small categories) and `Globular/ExtColimNormal.lean` (morphisms given by
morphisms of stages, and normal forms).

## Background

Recall from `Prerequisites/Directed.lean` that a directed set `I` (`DirectedOrder I`, blueprint
`def:directed-order`) is a nonempty set with a reflexive, transitive relation `≤` (`O.le`) in which
any two elements have an upper bound (`O.upper`), and that its category `O.cat` has exactly one
morphism `i → j` when `i ≤ j`, written `⟨h⟩` for a proof `h` of `i ≤ j`. A diagram of globular
extensions over `I` is a functor `S : O.cat → extCat` (blueprint `def:ext-cat`): `S.obj i` is the
globular extension `E_i`, `(S.obj i).cat` its underlying small category, and `S.map ⟨h⟩` the
morphism `F_{ij}`. For sets `X_i` and maps `p_{ij} : X_i → X_j` with `p_{jk} ∘ p_{ij} = p_{ik}`,
`O.agreeSetoid p ptrans` is the equivalence relation of agreement at a later stage on the pairs
`(i, x)` with `x ∈ X_i`, the elements of the dependent sum `Σ i, X_i` (blueprint
`def:directed-agree-equiv`). Recall from `Prerequisites/ArrowTriples.lean` that an arrow triple of a
small category `C` (`ArrowT C`, blueprint `def:arrow-triple`) is a triple `(a, b, f)` of objects
`a`, `b` and a morphism `f : a → b`, written `⟨a, b, f⟩`, and that a functor `G` acts on arrow
triples by `G_*(a, b, f) = (G(a), G(b), G(f))` (`G.arrowT`). `Quotient s` is the quotient of a type
by an equivalence relation `s`, and `Quotient.mk s u` is the class of `u`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular.ExtColim

open HomotopyHypothesis.CategoryTheory

variable {I : Type} {O : DirectedOrder I} (S : Functor O.cat extCat)

/-! ### The transition functors -/

/-- The transition functor: for a diagram `E` of globular extensions over a directed set `I` and
indices `i ≤ j`, the underlying functor of the morphism `F_{ij} : E_i → E_j` (no blueprint node of
its own). It is an abbreviation, so that it unfolds to `(S.map ⟨h⟩).functor`, the form in which
`IsUnderlyingColimit` (blueprint `def:underlying-colimit`) is stated. -/
abbrev transition {i j : I} (h : O.le i j) : Functor (S.obj i).cat (S.obj j).cat :=
  (S.map (X := i) (Y := j) ⟨h⟩).functor

/-- For a diagram `E` of globular extensions over a directed set `I` and an index `i`,
`F_{ii} = id_{E_i}` on underlying functors, by the law `E(i ≤ i) = id_{E_i}` of the functor `E` (no
blueprint node of its own). -/
theorem transition_refl (i : I) : transition S (O.le_refl i) = Functor.id (S.obj i).cat :=
  congrArg GlobularFunctor.functor (S.map_id i)

/-- For a diagram `E` of globular extensions over a directed set `I` and indices `i ≤ j ≤ k`,
`F_{jk} ∘ F_{ij} = F_{ik}` on underlying functors, by the law `E(j ≤ k) ∘ E(i ≤ j) = E(i ≤ k)` of
the functor `E` (no blueprint node of its own). -/
theorem transition_trans {i j k : I} (h₁ : O.le i j) (h₂ : O.le j k) :
    Functor.comp (transition S h₂) (transition S h₁) = transition S (O.le_trans h₁ h₂) := by
  have h : transition S (O.le_trans h₁ h₂) = Functor.comp (transition S h₂) (transition S h₁) :=
    congrArg GlobularFunctor.functor (S.map_comp (X := i) (Y := j) (Z := k) ⟨h₂⟩ ⟨h₁⟩)
  exact h.symm

/-- For a diagram `E` of globular extensions over a directed set `I`, indices `i ≤ j ≤ k` and an
object `x` of `E_i`, `F_{jk}(F_{ij}(x)) = F_{ik}(x)` (no blueprint node of its own). -/
theorem transition_trans_obj {i j k : I} (h₁ : O.le i j) (h₂ : O.le j k)
    (x : (S.obj i).cat.Obj) :
    (transition S h₂).obj ((transition S h₁).obj x) = (transition S (O.le_trans h₁ h₂)).obj x :=
  Functor.obj_eq_of_eq (transition_trans S h₁ h₂) x

/-- For a diagram `E` of globular extensions over a directed set `I`, indices `i ≤ j ≤ k` and an
arrow triple `t` of `E_i`, `(F_{jk})_*((F_{ij})_*(t)) = (F_{ik})_*(t)` (no blueprint node of its
own). -/
theorem transition_trans_arrowT {i j k : I} (h₁ : O.le i j) (h₂ : O.le j k)
    (t : ArrowT (S.obj i).cat) :
    (transition S h₂).arrowT ((transition S h₁).arrowT t)
      = (transition S (O.le_trans h₁ h₂)).arrowT t :=
  congrArg (fun G => Functor.arrowT G t) (transition_trans S h₁ h₂)

/-- An agreement of objects at a stage persists at every later stage (no blueprint node of its own):
for a diagram `E` of globular extensions over a directed set `I`, indices with `j ≤ m`, `j' ≤ m` and
`m ≤ M`, and objects `x` of `E_j` and `x'` of `E_{j'}` with `F_{jm}(x) = F_{j'm}(x')`, also
`F_{jM}(x) = F_{j'M}(x')`. Apply `F_{mM}` to the equation and use `F_{mM} ∘ F_{jm} = F_{jM}` and
`F_{mM} ∘ F_{j'm} = F_{j'M}`. -/
theorem transition_obj_eq_of_eq {j j' m M : I} (l : O.le j m) (l' : O.le j' m) (d : O.le m M)
    {x : (S.obj j).cat.Obj} {x' : (S.obj j').cat.Obj}
    (e : (transition S l).obj x = (transition S l').obj x') :
    (transition S (O.le_trans l d)).obj x = (transition S (O.le_trans l' d)).obj x' := by
  have e₁ : (transition S (O.le_trans l d)).obj x
      = (transition S d).obj ((transition S l).obj x) :=
    (transition_trans_obj S l d x).symm
  have e₂ : (transition S d).obj ((transition S l).obj x)
      = (transition S d).obj ((transition S l').obj x') :=
    congrArg (transition S d).obj e
  have e₃ : (transition S d).obj ((transition S l').obj x')
      = (transition S (O.le_trans l' d)).obj x' :=
    transition_trans_obj S l' d x'
  exact e₁.trans (e₂.trans e₃)

/-- An agreement of arrow triples at a stage persists at every later stage (no blueprint node of its
own): for a diagram `E` of globular extensions over a directed set `I`, indices with `j ≤ m`,
`j' ≤ m` and `m ≤ M`, and arrow triples `t` of `E_j` and `t'` of `E_{j'}` with
`(F_{jm})_*(t) = (F_{j'm})_*(t')`, also `(F_{jM})_*(t) = (F_{j'M})_*(t')`. Apply `(F_{mM})_*` to the
equation and use `F_{mM} ∘ F_{jm} = F_{jM}` and `F_{mM} ∘ F_{j'm} = F_{j'M}`. -/
theorem transition_arrowT_eq_of_eq {j j' m M : I} (l : O.le j m) (l' : O.le j' m)
    (d : O.le m M) {t : ArrowT (S.obj j).cat} {t' : ArrowT (S.obj j').cat}
    (e : (transition S l).arrowT t = (transition S l').arrowT t') :
    (transition S (O.le_trans l d)).arrowT t = (transition S (O.le_trans l' d)).arrowT t' := by
  have e₁ : (transition S (O.le_trans l d)).arrowT t
      = (transition S d).arrowT ((transition S l).arrowT t) :=
    (transition_trans_arrowT S l d t).symm
  have e₂ : (transition S d).arrowT ((transition S l).arrowT t)
      = (transition S d).arrowT ((transition S l').arrowT t') :=
    congrArg (transition S d).arrowT e
  have e₃ : (transition S d).arrowT ((transition S l').arrowT t')
      = (transition S (O.le_trans l' d)).arrowT t' :=
    transition_trans_arrowT S l' d t'
  exact e₁.trans (e₂.trans e₃)

/-! ### Objects and arrows -/

/-- The object classes `Ob_∞` (blueprint `def:ext-colim-objects` (1)): for a diagram `E` of globular
extensions over a directed set `I`, the quotient of the set of pairs `(i, x)` of an index `i` and an
object `x` of `E_i` by the equivalence relation of agreement (blueprint `def:directed-agree-equiv`)
for the maps `x ↦ F_{ij}(x)`: `(i, x)` and `(j, y)` are identified when `F_{ik}(x) = F_{jk}(y)` for
some `k` with `i ≤ k` and `j ≤ k`. -/
def Obj : Type :=
  Quotient (O.agreeSetoid (X := fun i => (S.obj i).cat.Obj)
    (fun {i j} (h : O.le i j) x => (S.map (X := i) (Y := j) ⟨h⟩).functor.obj x)
    (fun h₁ h₂ x => transition_trans_obj S h₁ h₂ x))

/-- The arrow classes `Ar_∞` (blueprint `def:ext-colim-objects` (2)): for a diagram `E` of globular
extensions over a directed set `I`, the quotient of the set of pairs `(i, t)` of an index `i` and an
arrow triple `t` of `E_i` by the equivalence relation of agreement (blueprint
`def:directed-agree-equiv`) for the maps `t ↦ (F_{ij})_*(t)`: `(i, t)` and `(j, t')` are identified
when `(F_{ik})_*(t) = (F_{jk})_*(t')` for some `k` with `i ≤ k` and `j ≤ k`. -/
def Arr : Type :=
  Quotient (O.agreeSetoid (X := fun i => ArrowT (S.obj i).cat)
    (fun {i j} (h : O.le i j) t => (S.map (X := i) (Y := j) ⟨h⟩).functor.arrowT t)
    (fun h₁ h₂ t => transition_trans_arrowT S h₁ h₂ t))

/-- The object class `[i, x]` of an object `x` of the stage `E_i` (blueprint `def:ext-colim-objects`
(1)). -/
def objOf (i : I) (x : (S.obj i).cat.Obj) : Obj S := Quotient.mk _ ⟨i, x⟩

/-- The arrow class `[i, t]` of an arrow triple `t` of the stage `E_i` (blueprint
`def:ext-colim-objects` (2)). -/
def arrOfT (i : I) (t : ArrowT (S.obj i).cat) : Arr S := Quotient.mk _ ⟨i, t⟩

/-- The arrow class `[i, f] = [i, (a, b, f)]` of a morphism `f : a → b` of the stage `E_i`
(blueprint `def:ext-colim-objects` (2)). -/
abbrev arrOf (i : I) {a b : (S.obj i).cat.Obj} (f : (S.obj i).cat.Hom a b) : Arr S :=
  arrOfT S i ⟨a, b, f⟩

/-- The law of the classes, for objects (blueprint `lem:ext-colim-push`): for a diagram `E` of
globular extensions over a directed set `I`, indices `i ≤ j` and an object `x` of `E_i`,
`[j, F_{ij}(x)] = [i, x]`. The two pairs agree at `j`, where `F_{jj}` is the identity. -/
theorem objOf_push {i j : I} (h : O.le i j) (x : (S.obj i).cat.Obj) :
    objOf S j ((S.map (X := i) (Y := j) ⟨h⟩).functor.obj x) = objOf S i x := by
  have e : (transition S (O.le_refl j)).obj ((transition S h).obj x) = (transition S h).obj x :=
    Functor.obj_eq_of_eq (transition_refl S j) ((transition S h).obj x)
  exact Quotient.sound ⟨j, O.le_refl j, h, e⟩

/-- The law of the classes, for arrow triples (blueprint `lem:ext-colim-push`): for a diagram `E` of
globular extensions over a directed set `I`, indices `i ≤ j` and an arrow triple `t` of `E_i`,
`[j, (F_{ij})_*(t)] = [i, t]`; for the triple `(a, b, f)` of a morphism `f` of `E_i` this is
`[j, F_{ij}(f)] = [i, f]`. The two pairs agree at `j`, where `F_{jj}` is the identity. -/
theorem arrOfT_push {i j : I} (h : O.le i j) (t : ArrowT (S.obj i).cat) :
    arrOfT S j ((S.map (X := i) (Y := j) ⟨h⟩).functor.arrowT t) = arrOfT S i t := by
  have e : (transition S (O.le_refl j)).arrowT ((transition S h).arrowT t)
      = (transition S h).arrowT t :=
    congrArg (fun G => Functor.arrowT G ((transition S h).arrowT t)) (transition_refl S j)
  exact Quotient.sound ⟨j, O.le_refl j, h, e⟩

/-- Equal object classes have representatives that agree at a later stage (no blueprint node of its
own): for a diagram `E` of globular extensions over a directed set `I`, and objects `x` of `E_i` and
`y` of `E_j` with `[i, x] = [j, y]`, there is `k` with `i ≤ k`, `j ≤ k` and `F_{ik}(x) = F_{jk}(y)`.
This is `Quotient.exact`, which needs that agreement is an equivalence relation and uses the axiom
of propositional extensionality. -/
theorem objOf_agree {i j : I} {x : (S.obj i).cat.Obj} {y : (S.obj j).cat.Obj}
    (h : objOf S i x = objOf S j y) :
    ∃ (k : I) (h₁ : O.le i k) (h₂ : O.le j k), (transition S h₁).obj x = (transition S h₂).obj y :=
  Quotient.exact h

/-- Equal arrow classes have representatives that agree at a later stage (no blueprint node of its
own): for a diagram `E` of globular extensions over a directed set `I`, and arrow triples `t` of
`E_i` and `t'` of `E_j` with `[i, t] = [j, t']`, there is `k` with `i ≤ k`, `j ≤ k` and
`(F_{ik})_*(t) = (F_{jk})_*(t')`. This is `Quotient.exact`, as for `objOf_agree`. -/
theorem arrOfT_agree {i j : I} {t : ArrowT (S.obj i).cat} {t' : ArrowT (S.obj j).cat}
    (h : arrOfT S i t = arrOfT S j t') :
    ∃ (k : I) (h₁ : O.le i k) (h₂ : O.le j k),
      (transition S h₁).arrowT t = (transition S h₂).arrowT t' :=
  Quotient.exact h

/-- Every arrow class is the class of a morphism of a stage (no blueprint node of its own): for a
diagram `E` of globular extensions over a directed set `I` and an arrow class `α`, there are an
index `k` and a morphism `f : a → b` of `E_k` with `α = [k, f]`, from a representative
`(k, (a, b, f))` of `α`. -/
theorem exists_arrOf (α : Arr S) :
    ∃ (k : I) (a b : (S.obj k).cat.Obj) (f : (S.obj k).cat.Hom a b), α = arrOf S k f := by
  obtain ⟨⟨k, ⟨a, b, f⟩⟩, rfl⟩ := Quotient.exists_rep α
  exact ⟨k, a, b, f, rfl⟩

/-! ### Endpoints -/

/-- The source `s_∞ : Ar_∞ → Ob_∞` of arrow classes (blueprint `def:ext-colim-endpoints`), with
`s_∞[i, (a, b, f)] = [i, a]`. It is well defined because an agreement of arrow triples at `k` is in
particular an agreement of their first entries at `k`. -/
def src : Arr S → Obj S :=
  Quotient.lift (fun u => objOf S u.1 u.2.1) (fun u w h => by
    obtain ⟨k, h₁, h₂, e⟩ := h
    have e₁ : (transition S h₁).obj u.2.1 = (transition S h₂).obj w.2.1 := congrArg Sigma.fst e
    exact Quotient.sound ⟨k, h₁, h₂, e₁⟩)

/-- The target `t_∞ : Ar_∞ → Ob_∞` of arrow classes (blueprint `def:ext-colim-endpoints`), with
`t_∞[i, (a, b, f)] = [i, b]`. It is well defined because an agreement of arrow triples at `k` is in
particular an agreement of their second entries at `k`. -/
def tgt : Arr S → Obj S :=
  Quotient.lift (fun u => objOf S u.1 u.2.2.1) (fun u w h => by
    obtain ⟨k, h₁, h₂, e⟩ := h
    have e₁ : (transition S h₁).obj u.2.2.1 = (transition S h₂).obj w.2.2.1 :=
      congrArg (fun s => s.2.1) e
    exact Quotient.sound ⟨k, h₁, h₂, e₁⟩)

/-- The source of `[i, f]`, for a morphism `f : a → b` of `E_i`, is `[i, a]` (unfolding equation of
blueprint `def:ext-colim-endpoints`; no node of its own). -/
theorem src_arrOf (i : I) {a b : (S.obj i).cat.Obj} (f : (S.obj i).cat.Hom a b) :
    src S (arrOf S i f) = objOf S i a := rfl

/-- The target of `[i, f]`, for a morphism `f : a → b` of `E_i`, is `[i, b]` (unfolding equation of
blueprint `def:ext-colim-endpoints`; no node of its own). -/
theorem tgt_arrOf (i : I) {a b : (S.obj i).cat.Obj} (f : (S.obj i).cat.Hom a b) :
    tgt S (arrOf S i f) = objOf S i b := rfl

end HomotopyHypothesis.Globular.ExtColim
