import HomotopyHypothesis.Lifting.Cofibrations
import HomotopyHypothesis.Prerequisites.ChainOfSteps
import HomotopyHypothesis.Prerequisites.Presentable

/-!
# The small object argument: hypotheses, factorizations and the chain

This file formalizes the first part of the section "The small object argument"
(`sec:lifting-small-object`) of the blueprint chapter "Lifting properties and the small object
argument" (`ch:lifting`): the hypotheses of the argument (`MorphismFamily.HasAttachments`,
`MorphismFamily.HasCellChainColimits`, `def:has-attachments`; `MorphismFamily.IsSmallRel`,
`def:small-relative`), separation relative to cell chains (`MorphismFamily.IsSeparatedRel`,
`def:separated-relative`), the smallness of finitely presentable objects
(`MorphismFamily.isSmallRel_of_isFinitelyPresentable`, `lem:finitely-presentable-small`), its two
conclusions (`MorphismFamily.HasCellFactorizations`, `def:cell-factorizations`;
`MorphismFamily.HasFunctorialCellFactorizations`, `def:functorial-cell-factorizations`) with
functorial factorizations (`FunctorialFactorization`, `def:functorial-factorization`) and the
passage from the second conclusion to the first
(`MorphismFamily.HasFunctorialCellFactorizations.hasCellFactorizations`,
`lem:functorial-cell-factorizations`), the attaching maps of the squares from a family to a morphism
(`MorphismFamily.squareMaps`, `def:square-attaching-maps`), and the chain the argument builds
(`MorphismFamily.smallObjectStage`, `MorphismFamily.smallObjectStep`,
`MorphismFamily.smallObjectChain`, `def:small-object-chain`) with its characteristic maps
(`MorphismFamily.smallObjectChar`, `def:small-object-char`) and its properties
(`lem:small-object-chain`). The maps between the chains of two morphisms induced by
a square are in `SmallObjectMaps.lean`; the factorization, the small object argument and its
consequence for cofibrations are in `SmallObjectFunctorial.lean`.

The chains are indexed by the natural numbers, and smallness is relative to the cell chains of the
family, not to transfinite composites. The construction follows the blueprint: the stages are
defined by recursion with the recursor `Nat.rec`, each stage together with its morphism to the
target `Y`, and the chain is the chain of these stages and steps (`ChainFrom.ofSteps`,
`def:chain-of-steps`), whose `n`-th object is the `n`-th stage only after a case distinction on
`n`; the lemmas `ofSteps_exists_leg_factor`, `ofSteps_desc_leg` and `ofSteps_hom_ext` read the
colimit cocones of such chains on the stages. A functorial factorization takes a square as two
morphisms with a proof of the square equation; no category of morphisms is defined.

## Background

Recall from `Attachments.lean` and `Complexes.lean` the attaching maps `A.AttachingMaps X`, the
attachments `A.IsCellAttachment g i c` (`def:family-attachment`) with the morphism out of them
`IsCellAttachment.lift` (`def:family-attachment-lift`), the cell chains `A.IsCellChain c`
(`def:cell-chain`) and the relative cell complexes `A.IsCellComplex f`
(`def:family-cell-complex`). Recall from `Prerequisites/ChainOfSteps.lean` that
`ChainFrom.ofSteps obj step` is the chain with stages `obj n` and steps `step n`, that
`ChainFrom.ofStepsCocone` is the cocone of a compatible family of morphisms out of the stages, and
that `ChainFrom.ofStepsLeg e n : obj n → V` reads the `n`-th leg of a cocone `e` on the stage
`obj n`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CategoryTheory

universe u

variable {C : Category.{u}}

/-- **Families with attachments** (blueprint `def:has-attachments` (1)): for every object `X` and
all attaching maps `g` for `A` on `X` there are an object `X'`, a morphism `i : X → X'` and
characteristic maps `c` such that `i` attaches `A`-cells to `X` along `g` with characteristic maps
`c`. -/
def MorphismFamily.HasAttachments (A : MorphismFamily C) : Prop :=
  ∀ (X : C.Obj) (g : A.AttachingMaps X), ∃ (X' : C.Obj) (i : C.Hom X X')
    (c : (k : g.Index) → C.Hom (A.tgt (g.label k)) X'), A.IsCellAttachment g i c

/-- **Colimits of cell chains** (blueprint `def:has-attachments` (2)): every `A`-cell chain has a
colimit cocone, with some vertex. -/
def MorphismFamily.HasCellChainColimits (A : MorphismFamily C) : Prop :=
  ∀ (X : C.Obj) (c : ChainFrom C X), A.IsCellChain c →
    ∃ (Z : C.Obj) (d : c.CoconeAt Z), d.IsColimit

/-- **Small objects relative to cell chains** (blueprint `def:small-relative`): an object `P` is
small relative to `A`-cell chains if for every `A`-cell chain `c` and every colimit cocone `d`
under `c`, `P` is small for the legs of `d` (`IsSmallFor`, `def:small-for-cocone`): every morphism
`P → Z` to the vertex is `d_n ∘ v` for some `n` and `v : P → X_n`. -/
def MorphismFamily.IsSmallRel (A : MorphismFamily C) (P : C.Obj) : Prop :=
  ∀ (X : C.Obj) (c : ChainFrom C X), A.IsCellChain c → ∀ (Z : C.Obj) (d : c.CoconeAt Z),
    d.IsColimit → IsSmallFor d.leg P

/-- **Separated objects relative to cell chains** (blueprint `def:separated-relative`): an object
`P` is separated relative to `A`-cell chains if for every `A`-cell chain `c` and every colimit
cocone `d` under `c`, `P` is separated for the legs of `d` (`IsSeparatedFor`,
`def:separated-for-cocone`). -/
def MorphismFamily.IsSeparatedRel (A : MorphismFamily C) (P : C.Obj) : Prop :=
  ∀ (X : C.Obj) (c : ChainFrom C X), A.IsCellChain c → ∀ (Z : C.Obj) (d : c.CoconeAt Z),
    d.IsColimit → IsSeparatedFor c.obj c.step d.leg P

/-- **Finitely presentable objects are small** (blueprint `lem:finitely-presentable-small`): for a
family `A` of morphisms of a category `C`, every finitely presentable object `P` of `C`
(`def:finitely-presentable`) is small relative to `A`-cell chains. A colimit cocone of a chain is a
colimit cocone of its stages and steps (`isChainColimit_iff`, `lem:chain-colimit-unbundled`), and
`P` is small for it (`isSmallFor_of_isFinitelyPresentable`, `lem:finitely-presentable-chain`).
That the steps attach `A`-cells is not used. -/
theorem MorphismFamily.isSmallRel_of_isFinitelyPresentable (A : MorphismFamily C) {P : C.Obj}
    (hP : IsFinitelyPresentable C P) : A.IsSmallRel P :=
  fun _ _ _ _ d hd => isSmallFor_of_isFinitelyPresentable hP ((isChainColimit_iff d).mp hd)

/-- **Cell factorizations** (blueprint `def:cell-factorizations`): every morphism `f : X → Y`
factors as `f = p ∘ j` with `j : X → Z` a relative `A`-cell complex and `p : Z → Y` an
`A`-injective morphism. -/
def MorphismFamily.HasCellFactorizations (A : MorphismFamily C) : Prop :=
  ∀ (X Y : C.Obj) (f : C.Hom X Y), ∃ (Z : C.Obj) (j : C.Hom X Z) (p : C.Hom Z Y),
    A.IsCellComplex j ∧ A.Inj p ∧ C.comp p j = f

/-- **Functorial factorization** (blueprint `def:functorial-factorization`) in a category `C`. To
every morphism `f : X → Y` it assigns an object `E(f)` (`mid f`) and morphisms
`L(f) : X → E(f)` (`left f`) and `R(f) : E(f) → Y` (`right f`) with `R(f) ∘ L(f) = f`; to every
square `(u, v)` from `f : X → Y` to `f' : X' → Y'`, given as the morphisms `u : X → X'` and
`v : Y → Y'` together with a proof of `f' ∘ u = v ∘ f`, it assigns a morphism
`E(u, v) : E(f) → E(f')` (`map u v h`) with `E(u, v) ∘ L(f) = L(f') ∘ u` and
`R(f') ∘ E(u, v) = v ∘ R(f)`. The identity square goes to the identity, and the composite of two
squares to the composite of their morphisms. No category of morphisms is defined: the squares are
data, and the last two conditions hold for every proof of the square equations. -/
structure FunctorialFactorization (C : Category.{u}) where
  mid : {X Y : C.Obj} → C.Hom X Y → C.Obj
  left : {X Y : C.Obj} → (f : C.Hom X Y) → C.Hom X (mid f)
  right : {X Y : C.Obj} → (f : C.Hom X Y) → C.Hom (mid f) Y
  right_comp_left : ∀ {X Y : C.Obj} (f : C.Hom X Y), C.comp (right f) (left f) = f
  map : {X Y X' Y' : C.Obj} → {f : C.Hom X Y} → {f' : C.Hom X' Y'} → (u : C.Hom X X') →
    (v : C.Hom Y Y') → C.comp f' u = C.comp v f → C.Hom (mid f) (mid f')
  map_left : ∀ {X Y X' Y' : C.Obj} {f : C.Hom X Y} {f' : C.Hom X' Y'} (u : C.Hom X X')
    (v : C.Hom Y Y') (h : C.comp f' u = C.comp v f),
    C.comp (map u v h) (left f) = C.comp (left f') u
  map_right : ∀ {X Y X' Y' : C.Obj} {f : C.Hom X Y} {f' : C.Hom X' Y'} (u : C.Hom X X')
    (v : C.Hom Y Y') (h : C.comp f' u = C.comp v f),
    C.comp (right f') (map u v h) = C.comp v (right f)
  map_id : ∀ {X Y : C.Obj} (f : C.Hom X Y) (h : C.comp f (C.id X) = C.comp (C.id Y) f),
    map (C.id X) (C.id Y) h = C.id (mid f)
  map_comp : ∀ {X Y X' Y' X'' Y'' : C.Obj} {f : C.Hom X Y} {f' : C.Hom X' Y'}
    {f'' : C.Hom X'' Y''} (u : C.Hom X X') (v : C.Hom Y Y') (u' : C.Hom X' X'') (v' : C.Hom Y' Y'')
    (h : C.comp f' u = C.comp v f) (h' : C.comp f'' u' = C.comp v' f')
    (h'' : C.comp f'' (C.comp u' u) = C.comp (C.comp v' v) f),
    map (C.comp u' u) (C.comp v' v) h'' = C.comp (map u' v' h') (map u v h)

/-- **Functorial cell factorizations** (blueprint `def:functorial-cell-factorizations`): there is a
functorial factorization `(E, L, R)` of `C` such that `L(f)` is a relative `A`-cell complex and
`R(f)` is `A`-injective for every morphism `f`. -/
def MorphismFamily.HasFunctorialCellFactorizations (A : MorphismFamily C) : Prop :=
  ∃ F : FunctorialFactorization C, (∀ (X Y : C.Obj) (f : C.Hom X Y), A.IsCellComplex (F.left f)) ∧
    ∀ (X Y : C.Obj) (f : C.Hom X Y), A.Inj (F.right f)

/-- **Functorial cell factorizations are cell factorizations** (blueprint
`lem:functorial-cell-factorizations`): if `A` has functorial cell factorizations, it has cell
factorizations. A morphism `f` factors as `R(f) ∘ L(f)`. -/
theorem MorphismFamily.HasFunctorialCellFactorizations.hasCellFactorizations
    {A : MorphismFamily C} (h : A.HasFunctorialCellFactorizations) : A.HasCellFactorizations := by
  obtain ⟨F, hl, hr⟩ := h
  intro X Y f
  exact ⟨F.mid f, F.left f, F.right f, hl X Y f, hr X Y f, F.right_comp_left f⟩

/-- **The attaching maps of the squares** (blueprint `def:square-attaching-maps`): for
`p : Z → Y`, the attaching maps for `A` on `Z` indexed by the squares from a member of `A` to `p`,
the triples `(λ, u, v)` of `λ ∈ Λ`, `u : P_λ → Z` and `v : Q_λ → Y` with `p ∘ u = v ∘ A_λ`; the
square `(λ, u, v)` has the member `λ` and the attaching map `u`. -/
def MorphismFamily.squareMaps (A : MorphismFamily C) {Z Y : C.Obj} (p : C.Hom Z Y) :
    A.AttachingMaps Z where
  Index := Σ l : A.Index,
    {q : C.Hom (A.src l) Z × C.Hom (A.tgt l) Y // C.comp p q.1 = C.comp q.2 (A.map l)}
  label q := q.1
  map q := q.2.val.1

/-- **The stages of the small object chain** (blueprint `def:small-object-chain`, the stages): for
a family `A` with attachments and `f : X → Y`, the stage `(X_n, p_n : X_n → Y)`, by recursion on
`n`. The first stage is `(X, f)`. The next stage after `(Z, p)` is the target of the chosen
attachment of `A`-cells to `Z` along the attaching maps of the squares to `p`, with the morphism to
`Y` that restricts to `p` and sends the characteristic map of a square `(λ, u, v)` to `v`. -/
noncomputable def MorphismFamily.smallObjectStage (A : MorphismFamily C) (hatt : A.HasAttachments)
    {X Y : C.Obj} (f : C.Hom X Y) (n : Nat) : Σ Z : C.Obj, C.Hom Z Y :=
  Nat.rec (motive := fun _ => Σ Z : C.Obj, C.Hom Z Y) ⟨X, f⟩
    (fun _ s => ⟨(hatt s.1 (A.squareMaps s.2)).choose,
      (hatt s.1 (A.squareMaps s.2)).choose_spec.choose_spec.choose_spec.lift Y s.2
        (fun q => q.2.val.2) (fun q => q.2.property.symm)⟩) n

/-- **The steps of the small object chain** (blueprint `def:small-object-chain`, the steps): the
step `x_n : X_n → X_{n+1}` is the chosen attachment of `A`-cells along the squares to `p_n`. -/
noncomputable def MorphismFamily.smallObjectStep (A : MorphismFamily C) (hatt : A.HasAttachments)
    {X Y : C.Obj} (f : C.Hom X Y) (n : Nat) :
    C.Hom (A.smallObjectStage hatt f n).1 (A.smallObjectStage hatt f (n + 1)).1 :=
  (hatt (A.smallObjectStage hatt f n).1
    (A.squareMaps (A.smallObjectStage hatt f n).2)).choose_spec.choose

/-- **The characteristic maps of the small object chain** (blueprint `def:small-object-char`): the
characteristic maps `c_{n,q}` chosen with the attachment `x_n` of `A`-cells along the squares to
`p_n` (`def:small-object-chain`), one for every square `q`. They are chosen once, together with the
attachment, and every later use refers to them. -/
noncomputable def MorphismFamily.smallObjectChar (A : MorphismFamily C) (hatt : A.HasAttachments)
    {X Y : C.Obj} (f : C.Hom X Y) (n : Nat) :
    (q : (A.squareMaps (A.smallObjectStage hatt f n).2).Index) →
      C.Hom (A.tgt q.1) (A.smallObjectStage hatt f (n + 1)).1 :=
  (hatt (A.smallObjectStage hatt f n).1
    (A.squareMaps (A.smallObjectStage hatt f n).2)).choose_spec.choose_spec.choose

/-- **The small object chain** (blueprint `def:small-object-chain`): the chain starting at `X`
whose `n`-th object is the stage `X_n` and whose `n`-th step is `x_n`. -/
noncomputable def MorphismFamily.smallObjectChain (A : MorphismFamily C) (hatt : A.HasAttachments)
    {X Y : C.Obj} (f : C.Hom X Y) : ChainFrom C X :=
  ChainFrom.ofSteps (fun n => (A.smallObjectStage hatt f n).1) (A.smallObjectStep hatt f)

section SmallObjectChain

variable (A : MorphismFamily C) (hatt : A.HasAttachments) {X Y : C.Obj} (f : C.Hom X Y)

/-- **The steps of the small object chain attach cells along the squares** (blueprint
`lem:small-object-chain` (a)): the step `x_n` attaches `A`-cells to `X_n` along the attaching maps
of the squares to `p_n`, with the chosen characteristic maps `c_{n,q}` (`smallObjectChar`), and
`p_{n+1} ∘ c_{n,q} = v` for every square `q = (λ, u, v)` to `p_n`. The equation is the second
equation of `def:family-attachment-lift` for `p_{n+1}`. -/
theorem MorphismFamily.smallObjectStep_isCellAttachment (n : Nat) :
    A.IsCellAttachment (A.squareMaps (A.smallObjectStage hatt f n).2)
        (A.smallObjectStep hatt f n) (A.smallObjectChar hatt f n) ∧
      ∀ q, C.comp (A.smallObjectStage hatt f (n + 1)).2 (A.smallObjectChar hatt f n q)
        = q.2.val.2 :=
  ⟨(hatt (A.smallObjectStage hatt f n).1
      (A.squareMaps (A.smallObjectStage hatt f n).2)).choose_spec.choose_spec.choose_spec,
    fun q => IsCellAttachment.lift_char
      (hatt (A.smallObjectStage hatt f n).1
        (A.squareMaps (A.smallObjectStage hatt f n).2)).choose_spec.choose_spec.choose_spec
      Y (A.smallObjectStage hatt f n).2 (fun q => q.2.val.2) (fun q => q.2.property.symm) q⟩

/-- **The morphisms to `Y` are compatible with the steps** (blueprint `lem:small-object-chain`
(b)): `p_{n+1} ∘ x_n = p_n` for every `n`. -/
theorem MorphismFamily.smallObjectStage_comp_step (n : Nat) :
    C.comp (A.smallObjectStage hatt f (n + 1)).2 (A.smallObjectStep hatt f n)
      = (A.smallObjectStage hatt f n).2 :=
  IsCellAttachment.lift_comp (A.smallObjectStep_isCellAttachment hatt f n).1 Y
    (A.smallObjectStage hatt f n).2 (fun q => q.2.val.2) (fun q => q.2.property.symm)

/-- **The small object chain is a cell chain** (blueprint `lem:small-object-chain`, the last
claim): every step of the small object chain attaches `A`-cells, by part (a). The steps of
`ChainFrom.ofSteps` are given by cases on the index, so the claim is checked for `0` and for
`k + 1`. -/
theorem MorphismFamily.isCellChain_smallObjectChain :
    A.IsCellChain (A.smallObjectChain hatt f) := by
  intro n
  cases n with
  | zero =>
    exact ⟨A.squareMaps (A.smallObjectStage hatt f 0).2, A.smallObjectChar hatt f 0,
      (A.smallObjectStep_isCellAttachment hatt f 0).1⟩
  | succ k =>
    exact ⟨A.squareMaps (A.smallObjectStage hatt f (k + 1)).2, A.smallObjectChar hatt f (k + 1),
      (A.smallObjectStep_isCellAttachment hatt f (k + 1)).1⟩

end SmallObjectChain

/-- A morphism into the vertex of a cocone under the chain of stages and steps that factors
through a leg factors through a leg read on a stage (no blueprint node of its own; a step of the
proof of `thm:functorial-small-object-argument`): if `d_n ∘ v = u` for some `n` and `v : P → c.obj n`, then
`d_n ∘ v' = u` for some `v' : P → obj n`, where `d_n` is read on the stage `obj n`
(`ChainFrom.ofStepsLeg`). The two readings agree case by case. -/
theorem ofSteps_exists_leg_factor {obj : Nat → C.Obj}
    {step : (n : Nat) → C.Hom (obj n) (obj (n + 1))} {Z P : C.Obj}
    (d : (ChainFrom.ofSteps obj step).CoconeAt Z) {u : C.Hom P Z}
    (h : ∃ (n : Nat) (v : C.Hom P ((ChainFrom.ofSteps obj step).obj n)), C.comp (d.leg n) v = u) :
    ∃ (n : Nat) (v : C.Hom P (obj n)), C.comp (ChainFrom.ofStepsLeg d n) v = u := by
  obtain ⟨n, v, hv⟩ := h
  cases n with
  | zero => exact ⟨0, v, hv⟩
  | succ k => exact ⟨k + 1, v, hv⟩

/-- A morphism out of the vertex of a cocone under the chain of stages and steps that carries
every leg to the corresponding leg of the cocone of a compatible family `ℓ_n` carries every leg
read on a stage to `ℓ_n` (no blueprint node of its own; used in `def:small-object-factorization`
and in the proof of `thm:functorial-small-object-argument`). -/
theorem ofSteps_desc_leg {obj : Nat → C.Obj} {step : (n : Nat) → C.Hom (obj n) (obj (n + 1))}
    {Z B : C.Obj} (d : (ChainFrom.ofSteps obj step).CoconeAt Z) (ℓ : (n : Nat) → C.Hom (obj n) B)
    (hℓ : ∀ n : Nat, C.comp (ℓ (n + 1)) (step n) = ℓ n) (p : C.Hom Z B)
    (hp : ∀ n : Nat, C.comp p (d.leg n) = (ChainFrom.ofStepsCocone ℓ hℓ).leg n) (n : Nat) :
    C.comp p (ChainFrom.ofStepsLeg d n) = ℓ n := by
  cases n with
  | zero => exact hp 0
  | succ k => exact hp (k + 1)

/-- Morphisms out of the vertex of a colimit cocone under the chain of stages and steps are
determined by their composites with the legs read on the stages (no blueprint node of its own; the
form of `lem:chain-colimit-hom-ext` used in `def:small-object-factorization`): if
`m ∘ d_n = m' ∘ d_n` for every `n`, with `d_n` read on the stage `obj n`, then `m = m'`. -/
theorem ofSteps_hom_ext {obj : Nat → C.Obj} {step : (n : Nat) → C.Hom (obj n) (obj (n + 1))}
    {Z W : C.Obj} {d : (ChainFrom.ofSteps obj step).CoconeAt Z} (hd : d.IsColimit)
    (m m' : C.Hom Z W)
    (h : ∀ n : Nat, C.comp m (ChainFrom.ofStepsLeg d n) = C.comp m' (ChainFrom.ofStepsLeg d n)) :
    m = m' := by
  refine hd.hom_ext m m' (fun n => ?_)
  cases n with
  | zero => exact h 0
  | succ k => exact h (k + 1)

end HomotopyHypothesis.CategoryTheory
