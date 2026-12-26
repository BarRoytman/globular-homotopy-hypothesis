import HomotopyHypothesis.Lifting.SmallObject

/-!
# Maps of small object chains along squares

This file formalizes the part "Maps of small object chains" of the section "The small object
argument" (`sec:lifting-small-object`) of the blueprint chapter "Lifting properties and the small
object argument" (`ch:lifting`): a square `(u, v)` from `f : X → Y` to `f' : X' → Y'` induces
morphisms `μ_n : X_n → X'_n` between the stages of the small object chains of `f` and `f'`
(`MorphismFamily.squareMapsPush`, `MorphismFamily.smallObjectStepMap`,
`MorphismFamily.smallObjectMap`, `def:small-object-chain-map`), compatible with the steps and the
characteristic maps (`lem:small-object-chain-map`) and with the morphisms to `Y` and `Y'`
(`def:small-object-chain-map` (3)); the identity square induces identities and a composite of
squares the composites
(`MorphismFamily.smallObjectMap_id`, `MorphismFamily.smallObjectMap_comp`,
`lem:small-object-chain-map-functorial`).

The formalization follows the blueprint. A square is given by its two morphisms and a proof of its
equation. The characteristic maps `c^f_{n,q}` of the step `x^f_n` are those chosen with the
attachment in `def:small-object-chain` (`MorphismFamily.smallObjectChar`, `def:small-object-char`),
the same for every use.
The morphisms `μ_n` are defined by recursion on `n` with the
recursor `Nat.rec`, each together with the equation `p'_n ∘ μ_n = v ∘ p_n` that the next step
needs; the step from `μ_n` to `μ_{n+1}` is `MorphismFamily.smallObjectStepMap`, the morphism out of
the attachment `x^f_n` given by `x^{f'}_n ∘ μ_n` and the characteristic maps of the pushed squares.
Equal squares have equal characteristic maps (`MorphismFamily.squareMaps_char_congr`, no blueprint
node of its own), which is how the identity and composite laws compare the pushed squares.

## Background

Recall from `SmallObject.lean` the attaching maps `A.squareMaps p` of the squares to `p : Z → Y`
(`def:square-attaching-maps`): an index is a triple `⟨λ, ⟨(a, b), h⟩⟩` of a member `λ`, morphisms
`a : P_λ → Z` and `b : Q_λ → Y`, and a proof `h` of `p ∘ a = b ∘ A_λ`. Recall the stages
`A.smallObjectStage hatt f n`, a pair `(X_n, p_n : X_n → Y)`, and the steps
`A.smallObjectStep hatt f n : X_n → X_{n+1}` of the small object chain of `f`
(`def:small-object-chain`); the step attaches `A`-cells along the squares to `p_n`, with the
chosen characteristic maps `A.smallObjectChar hatt f n q`, written `c_q`, such that
`p_{n+1} ∘ c_q = b` for every square `q = (λ, a, b)`, and `p_{n+1} ∘ x_n = p_n`
(`lem:small-object-chain`). `IsCellAttachment.lift` is the morphism out of an
attachment given by a morphism and characteristic data (`def:family-attachment-lift`), and
`IsCellAttachment.hom_ext` says that morphisms out of an attachment agreeing after the attachment
and after every characteristic map are equal (`lem:family-attachment-hom-ext`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CategoryTheory

universe u

variable {C : Category.{u}}

/-- The pushed square is a square (no blueprint node of its own; the well-definedness clause of
`def:small-object-chain-map` (1)): for a square `(m, v)` from `p : Z → Y` to `p' : Z' → Y'` and a
square `q = (λ, a, b)` to `p`, `p' ∘ (m ∘ a) = (v ∘ b) ∘ A_λ`. -/
theorem MorphismFamily.squareMapsPush_comm (A : MorphismFamily C) {Z Y Z' Y' : C.Obj}
    {p : C.Hom Z Y} {p' : C.Hom Z' Y'} (m : C.Hom Z Z') (v : C.Hom Y Y')
    (h : C.comp p' m = C.comp v p) (q : (A.squareMaps p).Index) :
    C.comp p' (C.comp m q.2.val.1) = C.comp (C.comp v q.2.val.2) (A.map q.1) := by
  refine Eq.trans (C.assoc p' m q.2.val.1).symm ?_
  refine Eq.trans (congrArg (fun t => C.comp t q.2.val.1) h) ?_
  refine Eq.trans (C.assoc v p q.2.val.1) ?_
  refine Eq.trans (congrArg (fun t => C.comp v t) q.2.property) ?_
  exact (C.assoc v q.2.val.2 (A.map q.1)).symm

/-- **The pushed squares** (blueprint `def:small-object-chain-map` (1)): a square `(m, v)` from
`p : Z → Y` to `p' : Z' → Y'`, that is `p' ∘ m = v ∘ p`, sends a square `q = (λ, a, b)` from a
member of `A` to `p` to the square `(λ, m ∘ a, v ∘ b)` to `p'`. -/
def MorphismFamily.squareMapsPush (A : MorphismFamily C) {Z Y Z' Y' : C.Obj} {p : C.Hom Z Y}
    {p' : C.Hom Z' Y'} (m : C.Hom Z Z') (v : C.Hom Y Y') (h : C.comp p' m = C.comp v p)
    (q : (A.squareMaps p).Index) : (A.squareMaps p').Index :=
  ⟨q.1, ⟨(C.comp m q.2.val.1, C.comp v q.2.val.2), A.squareMapsPush_comm m v h q⟩⟩

/-- Equal squares have equal characteristic maps (no blueprint node of its own): for a family `ch`
of morphisms indexed by the squares to `p`, the squares `(λ, a, b)` and `(λ, a', b')` with `a = a'`
and `b = b'` have the same morphism. -/
theorem MorphismFamily.squareMaps_char_congr (A : MorphismFamily C) {Z Y W : C.Obj}
    {p : C.Hom Z Y} (ch : (q : (A.squareMaps p).Index) → C.Hom (A.tgt q.1) W) (l : A.Index)
    {a a' : C.Hom (A.src l) Z} {b b' : C.Hom (A.tgt l) Y} (ha : a = a') (hb : b = b')
    (h : C.comp p a = C.comp b (A.map l)) (h' : C.comp p a' = C.comp b' (A.map l)) :
    ch ⟨l, ⟨(a, b), h⟩⟩ = ch ⟨l, ⟨(a', b'), h'⟩⟩ := by
  subst ha
  subst hb
  rfl

/-- **The step of the maps of small object chains** (blueprint `def:small-object-chain-map` (2)):
for `f : X → Y`, `f' : X' → Y'`, `v : Y → Y'`, a stage `n` and a morphism `m : X_n → X'_n` with
`p'_n ∘ m = v ∘ p_n`, the morphism `X_{n+1} → X'_{n+1}` out of the attachment `x_n` that restricts
to `x'_n ∘ m` along `x_n` and sends the characteristic map `c_q` of a square `q` to the
characteristic map `c'_{q'}` of the pushed square `q' = (m, v)_* q`. -/
noncomputable def MorphismFamily.smallObjectStepMap (A : MorphismFamily C)
    (hatt : A.HasAttachments) {X Y X' Y' : C.Obj} (f : C.Hom X Y) (f' : C.Hom X' Y')
    (v : C.Hom Y Y') (n : Nat)
    (m : C.Hom (A.smallObjectStage hatt f n).1 (A.smallObjectStage hatt f' n).1)
    (hm : C.comp (A.smallObjectStage hatt f' n).2 m = C.comp v (A.smallObjectStage hatt f n).2) :
    C.Hom (A.smallObjectStage hatt f (n + 1)).1 (A.smallObjectStage hatt f' (n + 1)).1 :=
  (A.smallObjectStep_isCellAttachment hatt f n).1.lift _
    (C.comp (A.smallObjectStep hatt f' n) m)
    (fun q => A.smallObjectChar hatt f' n (A.squareMapsPush m v hm q))
    (fun q => Eq.trans
      ((A.smallObjectStep_isCellAttachment hatt f' n).1.comm (A.squareMapsPush m v hm q))
      (C.assoc (A.smallObjectStep hatt f' n) m q.2.val.1).symm)

section StepMap

variable (A : MorphismFamily C) (hatt : A.HasAttachments) {X Y X' Y' : C.Obj} (f : C.Hom X Y)
  (f' : C.Hom X' Y') (v : C.Hom Y Y') (n : Nat)
  (m : C.Hom (A.smallObjectStage hatt f n).1 (A.smallObjectStage hatt f' n).1)
  (hm : C.comp (A.smallObjectStage hatt f' n).2 m = C.comp v (A.smallObjectStage hatt f n).2)

/-- The step map restricts to `x'_n ∘ m` along `x_n` (no blueprint node of its own; the first
equation of `def:family-attachment-lift` for the step map). -/
theorem MorphismFamily.smallObjectStepMap_comp_step :
    C.comp (A.smallObjectStepMap hatt f f' v n m hm) (A.smallObjectStep hatt f n)
      = C.comp (A.smallObjectStep hatt f' n) m :=
  IsCellAttachment.lift_comp _ _ _ _ _

/-- The step map sends the characteristic map of a square `q` to that of the pushed square (no
blueprint node of its own; the second equation of `def:family-attachment-lift` for the step map). -/
theorem MorphismFamily.smallObjectStepMap_comp_char
    (q : (A.squareMaps (A.smallObjectStage hatt f n).2).Index) :
    C.comp (A.smallObjectStepMap hatt f f' v n m hm) (A.smallObjectChar hatt f n q)
      = A.smallObjectChar hatt f' n (A.squareMapsPush m v hm q) :=
  IsCellAttachment.lift_char _ _ _ _ _ q

/-- The step map is compatible with the morphisms to `Y` and `Y'`: `p'_{n+1} ∘ m⁺ = v ∘ p_{n+1}`
(no blueprint node of its own; the inductive step of the recursion of
`def:small-object-chain-map` (3)). Both sides
agree after `x_n`, by `p_{n+1} ∘ x_n = p_n` and the hypothesis on `m`, and after every
characteristic map `c_q`, where both give `v ∘ b` for `q = (λ, a, b)`. -/
theorem MorphismFamily.smallObjectStepMap_right :
    C.comp (A.smallObjectStage hatt f' (n + 1)).2 (A.smallObjectStepMap hatt f f' v n m hm)
      = C.comp v (A.smallObjectStage hatt f (n + 1)).2 := by
  refine (A.smallObjectStep_isCellAttachment hatt f n).1.hom_ext _ _ ?_ (fun q => ?_)
  · -- After `x_n`: `p'_{n+1} ∘ m⁺ ∘ x_n = p'_{n+1} ∘ x'_n ∘ m = p'_n ∘ m = v ∘ p_n`.
    refine Eq.trans (C.assoc _ _ _) ?_
    refine Eq.trans (congrArg (fun t => C.comp (A.smallObjectStage hatt f' (n + 1)).2 t)
      (A.smallObjectStepMap_comp_step hatt f f' v n m hm)) ?_
    refine Eq.trans (C.assoc _ _ _).symm ?_
    refine Eq.trans (congrArg (fun t => C.comp t m) (A.smallObjectStage_comp_step hatt f' n)) ?_
    refine Eq.trans hm ?_
    refine Eq.trans (congrArg (fun t => C.comp v t) (A.smallObjectStage_comp_step hatt f n).symm) ?_
    exact (C.assoc _ _ _).symm
  · -- After `c_q`, `q = (λ, a, b)`: both sides are `v ∘ b`.
    refine Eq.trans (C.assoc _ _ _) ?_
    refine Eq.trans (congrArg (fun t => C.comp (A.smallObjectStage hatt f' (n + 1)).2 t)
      (A.smallObjectStepMap_comp_char hatt f f' v n m hm q)) ?_
    refine Eq.trans
      ((A.smallObjectStep_isCellAttachment hatt f' n).2 (A.squareMapsPush m v hm q)) ?_
    refine Eq.trans ?_ (C.assoc _ _ _).symm
    exact (congrArg (fun t => C.comp v t) ((A.smallObjectStep_isCellAttachment hatt f n).2 q)).symm

end StepMap

/-- **The maps of small object chains** (blueprint `def:small-object-chain-map` (3)): for a square
`(u, v)` from `f : X → Y` to `f' : X' → Y'`, that is `f' ∘ u = v ∘ f`, the morphisms
`μ_n : X_n → X'_n` between the stages of the small object chains of `f` and `f'`, defined by
recursion on `n` together with the equation `p'_n ∘ μ_n = v ∘ p_n`: `μ_0 = u`, and `μ_{n+1}` is the
step map of `μ_n` (`smallObjectStepMap`). -/
noncomputable def MorphismFamily.smallObjectMap (A : MorphismFamily C) (hatt : A.HasAttachments)
    {X Y X' Y' : C.Obj} {f : C.Hom X Y} {f' : C.Hom X' Y'} (u : C.Hom X X') (v : C.Hom Y Y')
    (h : C.comp f' u = C.comp v f) (n : Nat) :
    {m : C.Hom (A.smallObjectStage hatt f n).1 (A.smallObjectStage hatt f' n).1 //
      C.comp (A.smallObjectStage hatt f' n).2 m = C.comp v (A.smallObjectStage hatt f n).2} :=
  Nat.rec (motive := fun n =>
      {m : C.Hom (A.smallObjectStage hatt f n).1 (A.smallObjectStage hatt f' n).1 //
        C.comp (A.smallObjectStage hatt f' n).2 m = C.comp v (A.smallObjectStage hatt f n).2})
    ⟨u, h⟩
    (fun k m => ⟨A.smallObjectStepMap hatt f f' v k m.val m.property,
      A.smallObjectStepMap_right hatt f f' v k m.val m.property⟩) n

section ChainMap

variable (A : MorphismFamily C) (hatt : A.HasAttachments) {X Y X' Y' : C.Obj} {f : C.Hom X Y}
  {f' : C.Hom X' Y'} (u : C.Hom X X') (v : C.Hom Y Y') (h : C.comp f' u = C.comp v f) (n : Nat)

/-- **The maps of small object chains start at `u`** (blueprint `lem:small-object-chain-map` (a),
first part): `μ_0 = u`, by definition. -/
theorem MorphismFamily.smallObjectMap_zero : (A.smallObjectMap hatt u v h 0).val = u :=
  rfl

/-- **The maps of small object chains commute with the steps** (blueprint
`lem:small-object-chain-map` (a)): `μ_{n+1} ∘ x_n = x'_n ∘ μ_n`. -/
theorem MorphismFamily.smallObjectMap_comp_step :
    C.comp (A.smallObjectMap hatt u v h (n + 1)).val (A.smallObjectStep hatt f n)
      = C.comp (A.smallObjectStep hatt f' n) (A.smallObjectMap hatt u v h n).val :=
  A.smallObjectStepMap_comp_step hatt f f' v n _ _

/-- **The maps of small object chains on the characteristic maps** (blueprint
`lem:small-object-chain-map` (b)): `μ_{n+1} ∘ c_q = c'_{q'}` for every square `q` to `p_n`, where
`q' = (μ_n, v)_* q` is the pushed square. -/
theorem MorphismFamily.smallObjectMap_comp_char
    (q : (A.squareMaps (A.smallObjectStage hatt f n).2).Index) :
    C.comp (A.smallObjectMap hatt u v h (n + 1)).val (A.smallObjectChar hatt f n q)
      = A.smallObjectChar hatt f' n
          (A.squareMapsPush (A.smallObjectMap hatt u v h n).val v
            (A.smallObjectMap hatt u v h n).property q) :=
  A.smallObjectStepMap_comp_char hatt f f' v n _ _ q

end ChainMap

/-- **The identity square induces identities** (blueprint `lem:small-object-chain-map-functorial`
(1)): for `f : X → Y` and the identity square `(id_X, id_Y)` from `f` to `f`, `μ_n = id_{X_n}` for
every `n`. By induction on `n`: `μ_0 = id_X`; and `μ_{n+1}` agrees with the identity after `x_n`,
by `μ_{n+1} ∘ x_n = x_n ∘ μ_n`, and after every `c_q`, since the square pushed along
`(id_{X_n}, id_Y)` is `q` (`squareMaps_char_congr`). -/
theorem MorphismFamily.smallObjectMap_id (A : MorphismFamily C) (hatt : A.HasAttachments)
    {X Y : C.Obj} (f : C.Hom X Y) (h : C.comp f (C.id X) = C.comp (C.id Y) f) (n : Nat) :
    (A.smallObjectMap hatt (C.id X) (C.id Y) h n).val = C.id (A.smallObjectStage hatt f n).1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    refine (A.smallObjectStep_isCellAttachment hatt f k).1.hom_ext _ _ ?_
      (fun q => ?_)
    · -- After `x_k`: `μ_{k+1} ∘ x_k = x_k ∘ μ_k = x_k`.
      refine Eq.trans (A.smallObjectMap_comp_step hatt (C.id X) (C.id Y) h k) ?_
      refine Eq.trans (congrArg (fun t => C.comp (A.smallObjectStep hatt f k) t) ih) ?_
      exact Eq.trans (C.comp_id _) (C.id_comp _).symm
    · -- After `c_q`: the pushed square is `q`.
      refine Eq.trans (A.smallObjectMap_comp_char hatt (C.id X) (C.id Y) h k q) ?_
      refine Eq.trans ?_ (C.id_comp _).symm
      obtain ⟨l, ⟨⟨a, b⟩, hq⟩⟩ := q
      exact A.squareMaps_char_congr _ l
        (Eq.trans (congrArg (fun t => C.comp t a) ih) (C.id_comp a)) (C.id_comp b) _ _

/-- **A composite of squares induces the composites** (blueprint
`lem:small-object-chain-map-functorial` (2)): for squares `(u, v)` from `f` to `f'` and `(u', v')`
from `f'` to `f''`, the maps of the composite square `(u' ∘ u, v' ∘ v)` from `f` to `f''` are
`μ''_n = μ'_n ∘ μ_n`. By induction on `n`: both agree at `0`; at `n + 1` both sides agree after
`x_n`, by the step equations, and after every `c_q`, since pushing `q` along the composite square is
pushing it along `(μ_n, v)` and then along `(μ'_n, v')` (`squareMaps_char_congr`). -/
theorem MorphismFamily.smallObjectMap_comp (A : MorphismFamily C) (hatt : A.HasAttachments)
    {X Y X' Y' X'' Y'' : C.Obj} {f : C.Hom X Y} {f' : C.Hom X' Y'} {f'' : C.Hom X'' Y''}
    (u : C.Hom X X') (v : C.Hom Y Y') (u' : C.Hom X' X'') (v' : C.Hom Y' Y'')
    (h : C.comp f' u = C.comp v f) (h' : C.comp f'' u' = C.comp v' f')
    (h'' : C.comp f'' (C.comp u' u) = C.comp (C.comp v' v) f) (n : Nat) :
    (A.smallObjectMap hatt (C.comp u' u) (C.comp v' v) h'' n).val
      = C.comp (A.smallObjectMap hatt u' v' h' n).val (A.smallObjectMap hatt u v h n).val := by
  induction n with
  | zero => rfl
  | succ k ih =>
    refine (A.smallObjectStep_isCellAttachment hatt f k).1.hom_ext _ _ ?_
      (fun q => ?_)
    · -- After `x_k`: both sides are `x''_k ∘ μ'_k ∘ μ_k`.
      refine Eq.trans (A.smallObjectMap_comp_step hatt _ _ h'' k) ?_
      refine Eq.trans (congrArg (fun t => C.comp (A.smallObjectStep hatt f'' k) t) ih) ?_
      refine Eq.trans (C.assoc _ _ _).symm ?_
      refine Eq.trans (congrArg (fun t => C.comp t (A.smallObjectMap hatt u v h k).val)
        (A.smallObjectMap_comp_step hatt u' v' h' k).symm) ?_
      refine Eq.trans (C.assoc _ _ _) ?_
      refine Eq.trans (congrArg (fun t => C.comp (A.smallObjectMap hatt u' v' h' (k + 1)).val t)
        (A.smallObjectMap_comp_step hatt u v h k).symm) ?_
      exact (C.assoc _ _ _).symm
    · -- After `c_q`: the square pushed along the composite is pushed along `(μ_k, v)`, then
      -- along `(μ'_k, v')`.
      refine Eq.trans (A.smallObjectMap_comp_char hatt _ _ h'' k q) ?_
      refine Eq.trans ?_ (C.assoc _ _ _).symm
      refine Eq.trans ?_ (congrArg (fun t => C.comp (A.smallObjectMap hatt u' v' h' (k + 1)).val t)
        (A.smallObjectMap_comp_char hatt u v h k q)).symm
      refine Eq.trans ?_ (A.smallObjectMap_comp_char hatt u' v' h' k
        (A.squareMapsPush (A.smallObjectMap hatt u v h k).val v
          (A.smallObjectMap hatt u v h k).property q)).symm
      obtain ⟨l, ⟨⟨a, b⟩, hq⟩⟩ := q
      exact A.squareMaps_char_congr _ l
        (Eq.trans (congrArg (fun t => C.comp t a) ih) (C.assoc _ _ a)) (C.assoc v' v b) _ _

end HomotopyHypothesis.CategoryTheory
