import HomotopyHypothesis.Prerequisites.Category

/-!
# The category of globes

This file formalizes the section "The category of globes" of the blueprint chapter on globular
sets: the morphisms of globes (`def:globe-morphisms`), their identities and composition
(`def:globe-composition`) with the unit and associativity laws (`lem:globe-laws`), the category of
globes `𝔾` (`def:globe-category`), the faces `ε_{n,m}` (`def:globe-face`) with the closed form of
the coglobular relations (`lem:globe-comp-face`), and the classification `κ(f)` of a morphism of
globes (`def:globe-kind`) with the description of the hom-sets it yields (`lem:globe-hom`,
`lem:globe-face-kind`). The remaining lemmas of the section, on morphisms into a globe through its
top faces, are in `GlobeFace.lean`.

An object of `𝔾` is a natural number `n`, standing for the `n`-globe `D_n`. The hom-set `Hom n m`
is defined by recursion on both dimensions, so that `Hom (n + 1) (m + 1) = Hom n m` holds by
definition (`rem:globe-encoding`). Unwinding the recursion, `Hom n m` has one element, the identity,
when `n = m`; two elements, the faces `σ_{n,m}` and `τ_{n,m}`, when `n < m`; and none when `n > m`
(`rem:globe-description`). The composite `g ∘ f` is the label of `f` when `f` is a face out of
`D_0`, and `g` when `f` is the identity of `D_0` (clauses (1) and (2) of `def:globe-composition`).
This one rule contains the coglobular relations
`σ_{n+1,n+2} ∘ σ_{n,n+1} = τ_{n+1,n+2} ∘ σ_{n,n+1}` and
`σ_{n+1,n+2} ∘ τ_{n,n+1} = τ_{n+1,n+2} ∘ τ_{n,n+1}`. The lemmas are proved by induction on the
lower dimension, as in the blueprint.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular.Globe

/-- The two labels of `def:globe-morphisms`: `sigma` is the source label `σ` and `tau` the target
label `τ`. -/
inductive Face : Type where
  | sigma : Face
  | tau : Face

/-- **Morphisms of globes** (blueprint `def:globe-morphisms`). `Hom n m` is the set
`Hom_𝔾(D_n, D_m)` of morphisms from the `n`-globe to the `m`-globe, defined by recursion on `n` and
`m`: a point when `n = m = 0`, the two labels when `n = 0 < m`, empty when `m = 0 < n`, and
`Hom (n + 1) (m + 1) = Hom n m`. -/
def Hom : Nat → Nat → Type
  | 0, 0 => Unit
  | 0, _ + 1 => Face
  | _ + 1, 0 => Empty
  | n + 1, m + 1 => Hom n m

/-- The recursive clause of `def:globe-morphisms` as an equation:
`Hom_𝔾(D_{n+1}, D_{m+1}) = Hom_𝔾(D_n, D_m)`. It holds by definition and has no blueprint node of its
own. -/
theorem Hom_succ_succ (n m : Nat) : Hom (n + 1) (m + 1) = Hom n m := rfl

/-- The identity `id_n` of the `n`-globe (blueprint `def:globe-composition`), defined by recursion:
`id_0` is the point of `Hom_𝔾(D_0, D_0)` and `id_{n+1} = id_n`. -/
def id : (n : Nat) → Hom n n
  | 0 => Unit.unit
  | n + 1 => id n

/-- The composite of morphisms of globes (blueprint `def:globe-composition`): `comp g f` is
`g ∘ f` for `f : D_n → D_m` and `g : D_m → D_k`. The clauses are those of the blueprint: if
`n = m = 0` the composite is `g`; if `n = 0` and `m, k ≥ 1` it is the label `f`; if `n, m, k ≥ 1`
it is computed one dimension lower. The other cases are empty, one of the two hom-sets being
empty. -/
def comp : {n m k : Nat} → Hom m k → Hom n m → Hom n k
  | 0, 0, _, g, _ => g
  | 0, _ + 1, 0, g, _ => Empty.elim g
  | 0, _ + 1, _ + 1, _, f => f
  | _ + 1, 0, _, _, f => Empty.elim f
  | _ + 1, _ + 1, 0, g, _ => Empty.elim g
  | n + 1, m + 1, k + 1, g, f => comp (n := n) (m := m) (k := k) g f

/-- The face `ε_{n,m} : D_n → D_m` with label `ε` (blueprint `def:globe-face`), for `n < m`:
`ε_{0,m}` is the label `ε` and `ε_{n+1,m+1} = ε_{n,m}`. The faces with labels `sigma` and `tau` are
the source face `σ_{n,m}` and the target face `τ_{n,m}`. -/
def face : (n m : Nat) → n < m → Face → Hom n m
  | 0, 0, h, _ => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _, e => e
  | n + 1, 0, h, _ => absurd h (Nat.not_lt_zero (n + 1))
  | n + 1, m + 1, h, e => face n m (Nat.lt_of_succ_lt_succ h) e

/-- The set `K(n, m)` of classification symbols of `def:globe-kind`: the symbol `id(n)` in
`K(n, n)`, and for `n < m` the symbols `face(σ)` and `face(τ)` in `K(n, m)`. For `n > m` the set is
empty. -/
inductive Classify : Nat → Nat → Type where
  | id (n : Nat) : Classify n n
  | face {n m : Nat} (h : n < m) (e : Face) : Classify n m

/-- A classification symbol moved one dimension up, `K(n, m) → K(n + 1, m + 1)` (blueprint
`def:globe-kind`): `id(n)` goes to `id(n + 1)`, and `face(ε)` to `face(ε)`. This is the recursive
clause of the classification: the classification of a morphism `D_{n+1} → D_{m+1}` is obtained
from its classification as a morphism `D_n → D_m` by this map. -/
def Classify.succ : {n m : Nat} → Classify n m → Classify (n + 1) (m + 1)
  | n, _, Classify.id _ => Classify.id (n + 1)
  | _, _, Classify.face h e => Classify.face (Nat.succ_lt_succ h) e

/-- **The classification of a morphism of globes** (blueprint `def:globe-kind`): `classify n m f`
is the symbol `κ(f) ∈ K(n, m)`, which says whether `f : D_n → D_m` is the identity or a face, and
with which label. It is defined by recursion: `κ` of the point of `Hom_𝔾(D_0, D_0)` is `id(0)`,
`κ` of a label `f : D_0 → D_{m+1}` is `face(f)`, and on `Hom_𝔾(D_{n+1}, D_{m+1}) = Hom_𝔾(D_n, D_m)`
it is `Classify.succ` applied to the classification one dimension lower. -/
def classify : (n m : Nat) → Hom n m → Classify n m
  | 0, 0, _ => Classify.id 0
  | 0, m + 1, e => Classify.face (Nat.zero_lt_succ m) e
  | _ + 1, 0, f => Empty.elim f
  | n + 1, m + 1, f => Classify.succ (classify n m f)

/-- Whether a classification symbol is a face symbol: `false` for `id(n)` and `true` for
`face(ε)`. It has no blueprint node of its own; the proof of `lem:globe-hom` (2) (`eq_face`) uses it
to tell the two kinds of symbol apart. -/
def Classify.isFace : {n m : Nat} → Classify n m → Bool
  | _, _, Classify.id _ => false
  | _, _, Classify.face _ _ => true

/-- The label of a classification symbol with default `d` (blueprint `def:globe-kind`): the label
`ε` of the symbol `face(ε)`, and `d` for the symbol `id(n)`, which carries no label. It reads the
label off a face symbol in the proofs of `lem:globe-hom` (2) (`eq_face`) and of
`lem:globe-face-label` (`face_inj`, in `GlobeFace.lean`). -/
def Classify.label : {n m : Nat} → Classify n m → Face → Face
  | _, _, Classify.id _, d => d
  | _, _, Classify.face _ e, _ => e

/-- The recursive clause of `def:globe-kind` as an equation: the classification `κ(f)` of
`f : D_{n+1} → D_{m+1}` is its classification as a morphism `D_n → D_m`, moved one dimension up by
`Classify.succ`. It holds by definition, has no blueprint node of its own, and serves the inductive
step of the proof of `lem:globe-hom` (2) (`eq_face`). -/
theorem classify_succ_succ (n m : Nat) (f : Hom (n + 1) (m + 1)) :
    classify (n + 1) (m + 1) f = Classify.succ (classify n m f) := rfl

/-- **Left unit law** (blueprint `lem:globe-laws`): `id_m ∘ f = f` for every morphism of globes
`f : D_n → D_m`. -/
theorem id_comp : ∀ (n m : Nat) (f : Hom n m), comp (id m) f = f := by
  intro n
  induction n with
  | zero =>
    intro m f
    cases m with
    | zero => rfl
    | succ _ => rfl
  | succ n ih =>
    intro m f
    cases m with
    | zero => exact Empty.elim f
    | succ m => exact ih m f

/-- **Right unit law** (blueprint `lem:globe-laws`): `f ∘ id_n = f` for every morphism of globes
`f : D_n → D_m`. -/
theorem comp_id : ∀ (n m : Nat) (f : Hom n m), comp f (id n) = f := by
  intro n
  induction n with
  | zero =>
    intro m f
    cases m with
    | zero => rfl
    | succ _ => rfl
  | succ n ih =>
    intro m f
    cases m with
    | zero => exact Empty.elim f
    | succ m => exact ih m f

/-- **Associativity** (blueprint `lem:globe-laws`): `(h ∘ g) ∘ f = h ∘ (g ∘ f)` for morphisms of
globes `f : D_n → D_m`, `g : D_m → D_k` and `h : D_k → D_l`. -/
theorem assoc : ∀ (n m k l : Nat) (h : Hom k l) (g : Hom m k) (f : Hom n m),
    comp (comp h g) f = comp h (comp g f) := by
  intro n
  induction n with
  | zero =>
    intro m k l h g f
    cases m with
    | zero => rfl
    | succ _ =>
      cases k with
      | zero => exact Empty.elim g
      | succ _ =>
        cases l with
        | zero => exact Empty.elim h
        | succ _ => rfl
  | succ n ih =>
    intro m k l h g f
    cases m with
    | zero => exact Empty.elim f
    | succ m =>
      cases k with
      | zero => exact Empty.elim g
      | succ k =>
        cases l with
        | zero => exact Empty.elim h
        | succ l => exact ih m k l h g f

/-- **Endomorphisms of a globe** (blueprint `lem:globe-hom` (1)): every morphism of globes
`f : D_n → D_n` is `id_n`. -/
theorem eq_id : ∀ (n : Nat) (f : Hom n n), f = Globe.id n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih => intro f; exact ih f

/-- **The classification of a face** (blueprint `lem:globe-face-kind`): for `n < m` and a label
`ε`, `κ(ε_{n,m}) = face(ε)`. -/
theorem classify_face : ∀ (n m : Nat) (h : n < m) (e : Face),
    classify n m (face n m h e) = Classify.face h e := by
  intro n
  induction n with
  | zero =>
    intro m h e
    cases m with
    | zero => exact absurd h (Nat.lt_irrefl 0)
    | succ _ => rfl
  | succ n ih =>
    intro m h e
    cases m with
    | zero => exact absurd h (Nat.not_lt_zero (n + 1))
    | succ m => exact congrArg Classify.succ (ih m (Nat.lt_of_succ_lt_succ h) e)

/-- **A morphism classified as a face is that face** (blueprint `lem:globe-hom` (2)): for `n < m`,
a morphism of globes `f : D_n → D_m` and a label `ε`, if `κ(f) = face(ε)` then `f = ε_{n,m}`.
Together with `eq_id` this says that `Hom_𝔾(D_n, D_m)` is `{id_n}` for `n = m` and consists of the
faces `σ_{n,m}`, `τ_{n,m}` for `n < m` (`rem:globe-description`). -/
theorem eq_face : ∀ (n m : Nat) (f : Hom n m) (h : n < m) (e : Face),
    classify n m f = Classify.face h e → f = face n m h e := by
  intro n
  induction n with
  | zero =>
    intro m f h e hc
    cases m with
    | zero => exact absurd h (Nat.lt_irrefl 0)
    | succ _ =>
      -- For `n = 0` the morphism `f` is a label and `κ(f) = face(f)`; the labels of the two
      -- sides of the hypothesis give `f = ε`.
      exact congrArg (fun c => Classify.label c Face.sigma) hc
  | succ n ih =>
    intro m f h e hc
    cases m with
    | zero => exact absurd h (Nat.not_lt_zero (n + 1))
    | succ m =>
      rw [classify_succ_succ] at hc
      cases hcc : classify n m f with
      | id =>
        rw [hcc] at hc
        exact Bool.noConfusion (congrArg Classify.isFace hc)
      | face h' e' =>
        rw [hcc] at hc
        have hee : e' = e := congrArg (fun c => Classify.label c Face.sigma) hc
        have hfe : classify n m f = Classify.face h' e := by rw [hcc, hee]
        exact ih m f h' e hfe

/-- **Composites with a face** (blueprint `lem:globe-comp-face`): for `n < m`, `n < k`, a morphism
of globes `a : D_m → D_k` and a label `ε`, `a ∘ ε_{n,m} = ε_{n,k}`. This is the closed form of the
coglobular relations (`rem:globe-description`). -/
theorem comp_face : ∀ (n m k : Nat) (a : Hom m k) (h : n < m) (h' : n < k) (e : Face),
    comp a (face n m h e) = face n k h' e := by
  intro n
  induction n with
  | zero =>
    intro m k a h h' e
    cases m with
    | zero => exact absurd h (Nat.lt_irrefl 0)
    | succ _ =>
      cases k with
      | zero => exact absurd h' (Nat.not_lt_zero 0)
      | succ _ => rfl
  | succ n ih =>
    intro m k a h h' e
    cases m with
    | zero => exact absurd h (Nat.not_lt_zero (n + 1))
    | succ m =>
      cases k with
      | zero => exact absurd h' (Nat.not_lt_zero (n + 1))
      | succ k => exact ih m k a (Nat.lt_of_succ_lt_succ h) (Nat.lt_of_succ_lt_succ h') e

/-- **The category of globes** `𝔾` (blueprint `def:globe-category`): the small category whose
objects are the natural numbers, `n` standing for `D_n`, with the morphisms of globes, their
identities and their composition. The category laws are `lem:globe-laws`. -/
def category : CategoryTheory.SmallCategory where
  Obj := Nat
  Hom := Hom
  id := Globe.id
  comp := Globe.comp
  id_comp := fun {n m} f => id_comp n m f
  comp_id := fun {n m} f => comp_id n m f
  assoc := fun {n m k l} h g f => assoc n m k l h g f

/-- The objects of the category of globes `𝔾` are the natural numbers, `n` standing for the
`n`-globe `D_n` (`def:globe-category`). The equation holds by definition and has no blueprint node
of its own. -/
theorem category_Obj : category.Obj = Nat := rfl

/-- The morphisms `D_n → D_m` of the category of globes `𝔾` are the morphisms of globes of
`def:globe-morphisms` (`def:globe-category`). The equation holds by definition and has no blueprint
node of its own. -/
theorem category_Hom (n m : Nat) : category.Hom n m = Hom n m := rfl

end HomotopyHypothesis.Globular.Globe
