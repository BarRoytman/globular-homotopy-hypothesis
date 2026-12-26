import HomotopyHypothesis.Prerequisites.Iso

/-!
# Lifting properties

This file formalizes the section "Lifting properties" (`sec:lifting-properties`) of the blueprint
chapter "Lifting properties and the small object argument" (`ch:lifting`): families of morphisms
(`MorphismFamily`, `def:morphism-family`), the lifting property of a morphism against another
(`HasLift`, `def:lifting-property`), the injectives of a family and the morphisms with the left
lifting property against all of them (`MorphismFamily.Inj`, `MorphismFamily.Llp`,
`def:injective`), retracts of morphisms (`IsRetract`, `def:morphism-retract`), the closure of
lifting properties under isomorphisms (`lem:lifting-iso`), composites (`lem:lifting-comp`) and
retracts (`lem:lifting-retract`, `lem:llp-closure`), and the union of two families
(`MorphismFamily.union`, `def:family-union`) with its injectives (`MorphismFamily.inj_union_iff`,
`lem:injective-union`). Nothing is assumed of the category.

The formalization follows the blueprint. A square from `f : A → B` to `p : X → Y` is a pair of
morphisms `u : A → X`, `v : B → Y` with `p ∘ u = v ∘ f`, and a lift is a morphism `w : B → X` with
`w ∘ f = u` and `p ∘ w = v`. In Lean `C.comp g f` is the composite `g ∘ f`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CategoryTheory

universe u

/-- **Family of morphisms** (blueprint `def:morphism-family`): a set `Λ` (`Index`) and, for every
`λ ∈ Λ`, a morphism `A_λ : P_λ → Q_λ` (`map λ`) of `C` with source `P_λ` (`src λ`) and target
`Q_λ` (`tgt λ`). The index set is a set of the lowest universe, as for cell data. -/
structure MorphismFamily (C : Category.{u}) where
  Index : Type
  src : Index → C.Obj
  tgt : Index → C.Obj
  map : (l : Index) → C.Hom (src l) (tgt l)

variable {C : Category.{u}}

/-- **The lifting property** (blueprint `def:lifting-property`): `f : A → B` has the left lifting
property against `p : X → Y`, and `p` the right lifting property against `f`, if for all
`u : A → X` and `v : B → Y` with `p ∘ u = v ∘ f` there is `w : B → X` with `w ∘ f = u` and
`p ∘ w = v`. -/
def HasLift {A B X Y : C.Obj} (f : C.Hom A B) (p : C.Hom X Y) : Prop :=
  ∀ (u : C.Hom A X) (v : C.Hom B Y), C.comp p u = C.comp v f →
    ∃ w : C.Hom B X, C.comp w f = u ∧ C.comp p w = v

/-- **Injectives of a family** (blueprint `def:injective`, first part): `p` is `A`-injective if it
has the right lifting property against every member `A_λ` of the family `A`. -/
def MorphismFamily.Inj (A : MorphismFamily C) {X Y : C.Obj} (p : C.Hom X Y) : Prop :=
  ∀ l : A.Index, HasLift (A.map l) p

/-- **The left lifting property against the injectives** (blueprint `def:injective`, second part):
`f` lies in `Llp(Inj A)` if it has the left lifting property against every `A`-injective
morphism. -/
def MorphismFamily.Llp (A : MorphismFamily C) {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∀ {E B : C.Obj} (p : C.Hom E B), A.Inj p → HasLift f p

/-- **Isomorphisms have the left lifting property against every morphism** (blueprint
`lem:lifting-iso`, first part): for an isomorphism `e : A ≅ B` and every `p`, the lift of a square
`(u, v)` is `u ∘ e⁻¹`. -/
theorem HasLift.of_iso_left {A B X Y : C.Obj} (e : Iso (C := C) A B) (p : C.Hom X Y) :
    HasLift e.hom p := by
  intro u v h
  refine ⟨C.comp u e.inv, ?_, ?_⟩
  · -- `(u ∘ e⁻¹) ∘ e = u`.
    refine Eq.trans (C.assoc u e.inv e.hom) ?_
    exact Eq.trans (congrArg (fun t => C.comp u t) e.inv_hom) (C.comp_id u)
  · -- `p ∘ u ∘ e⁻¹ = v ∘ e ∘ e⁻¹ = v`.
    refine Eq.trans (C.assoc p u e.inv).symm ?_
    refine Eq.trans (congrArg (fun t => C.comp t e.inv) h) ?_
    refine Eq.trans (C.assoc v e.hom e.inv) ?_
    exact Eq.trans (congrArg (fun t => C.comp v t) e.hom_inv) (C.comp_id v)

/-- **Every morphism has the left lifting property against an isomorphism** (blueprint
`lem:lifting-iso`, second part): for every `f` and an isomorphism `e : X ≅ Y`, the lift of a
square `(u, v)` is `e⁻¹ ∘ v`. -/
theorem HasLift.of_iso_right {A B X Y : C.Obj} (f : C.Hom A B) (e : Iso (C := C) X Y) :
    HasLift f e.hom := by
  intro u v h
  refine ⟨C.comp e.inv v, ?_, ?_⟩
  · -- `e⁻¹ ∘ v ∘ f = e⁻¹ ∘ e ∘ u = u`.
    refine Eq.trans (C.assoc e.inv v f) ?_
    refine Eq.trans (congrArg (fun t => C.comp e.inv t) h.symm) ?_
    refine Eq.trans (C.assoc e.inv e.hom u).symm ?_
    exact Eq.trans (congrArg (fun t => C.comp t u) e.inv_hom) (C.id_comp u)
  · -- `e ∘ e⁻¹ ∘ v = v`.
    refine Eq.trans (C.assoc e.hom e.inv v).symm ?_
    exact Eq.trans (congrArg (fun t => C.comp t v) e.hom_inv) (C.id_comp v)

/-- **Composites on the left** (blueprint `lem:lifting-comp`, first part): if `f : A → B` and
`g : B → D` have the left lifting property against `p`, so does `g ∘ f`. A square `(u, v)` from
`g ∘ f` gives the square `(u, v ∘ g)` from `f`, whose lift `w` gives the square `(w, v)` from
`g`. -/
theorem HasLift.comp_left {A B D X Y : C.Obj} {f : C.Hom A B} {g : C.Hom B D} {p : C.Hom X Y}
    (hf : HasLift f p) (hg : HasLift g p) : HasLift (C.comp g f) p := by
  intro u v h
  -- Step 1: the square `(u, v ∘ g)` from `f`, `p ∘ u = v ∘ g ∘ f`, and its lift `w`.
  have hsq₁ : C.comp p u = C.comp (C.comp v g) f := Eq.trans h (C.assoc v g f).symm
  obtain ⟨w, hwf, hpw⟩ := hf u (C.comp v g) hsq₁
  -- Step 2: the square `(w, v)` from `g`, `p ∘ w = v ∘ g`, and its lift `w'`.
  obtain ⟨w', hw'g, hpw'⟩ := hg w v hpw
  -- Step 3: `w'` lifts the square from `g ∘ f`: `w' ∘ g ∘ f = w ∘ f = u`.
  have hw'gf : C.comp w' (C.comp g f) = u :=
    Eq.trans (C.assoc w' g f).symm (Eq.trans (congrArg (fun t => C.comp t f) hw'g) hwf)
  exact ⟨w', hw'gf, hpw'⟩

/-- **Composites on the right** (blueprint `lem:lifting-comp`, second part): if `f` has the left
lifting property against `p : X → Y` and `q : Y → Z`, it has it against `q ∘ p`. A square
`(u, v)` to `q ∘ p` gives the square `(p ∘ u, v)` to `q`, whose lift `w` gives the square `(u, w)`
to `p`. -/
theorem HasLift.comp_right {A B X Y Z : C.Obj} {f : C.Hom A B} {p : C.Hom X Y} {q : C.Hom Y Z}
    (hp : HasLift f p) (hq : HasLift f q) : HasLift f (C.comp q p) := by
  intro u v h
  -- Step 1: the square `(p ∘ u, v)` to `q`, `q ∘ p ∘ u = v ∘ f`, and its lift `w`.
  have hsq₁ : C.comp q (C.comp p u) = C.comp v f := Eq.trans (C.assoc q p u).symm h
  obtain ⟨w, hwf, hqw⟩ := hq (C.comp p u) v hsq₁
  -- Step 2: the square `(u, w)` to `p`, `p ∘ u = w ∘ f`, and its lift `w'`.
  obtain ⟨w', hw'f, hpw'⟩ := hp u w hwf.symm
  -- Step 3: `w'` lifts the square to `q ∘ p`: `q ∘ p ∘ w' = q ∘ w = v`.
  have hqpw' : C.comp (C.comp q p) w' = v :=
    Eq.trans (C.assoc q p w') (Eq.trans (congrArg (fun t => C.comp q t) hpw') hqw)
  exact ⟨w', hw'f, hqpw'⟩

/-- **Retracts of morphisms** (blueprint `def:morphism-retract`). Let `C` be a category and
`f : X → Y`, `g : X' → Y'` morphisms of `C`. The morphism `f` is a retract of `g` if there are
morphisms `i : X → X'`, `r : X' → X`, `i' : Y → Y'` and `r' : Y' → Y` of `C` with `r ∘ i = id_X`,
`r' ∘ i' = id_Y`, `g ∘ i = i' ∘ f` and `r' ∘ g = f ∘ r`. -/
def IsRetract (C : Category.{u}) {X Y X' Y' : C.Obj} (f : C.Hom X Y) (g : C.Hom X' Y') : Prop :=
  ∃ (i : C.Hom X X') (r : C.Hom X' X) (i' : C.Hom Y Y') (r' : C.Hom Y' Y),
    C.comp r i = C.id X ∧ C.comp r' i' = C.id Y ∧ C.comp g i = C.comp i' f ∧
      C.comp r' g = C.comp f r

/-- **Retracts on the left** (blueprint `lem:lifting-retract`, first part): if `f` is a retract of
`g` and `g` has the left lifting property against `p`, so does `f`. With the morphisms
`i, r, i', r'` of the retract, a square `(u, v)` from `f` gives the square `(u ∘ r, v ∘ r')` from
`g`, and the lift `w` of the latter gives the lift `w ∘ i'` of the former. -/
theorem HasLift.of_retract_left {A B A' B' X Y : C.Obj} {f : C.Hom A B} {g : C.Hom A' B'}
    {p : C.Hom X Y} (h : IsRetract C f g) (hg : HasLift g p) : HasLift f p := by
  obtain ⟨i, r, i', r', hri, hri', hgi, hrg⟩ := h
  intro u v huv
  -- The square from `g`: `p ∘ u ∘ r = v ∘ f ∘ r = v ∘ r' ∘ g`.
  have hsq : C.comp p (C.comp u r) = C.comp (C.comp v r') g := by
    refine Eq.trans (C.assoc p u r).symm ?_
    refine Eq.trans (congrArg (fun t => C.comp t r) huv) ?_
    refine Eq.trans (C.assoc v f r) ?_
    refine Eq.trans (congrArg (fun t => C.comp v t) hrg.symm) ?_
    exact (C.assoc v r' g).symm
  refine Exists.elim (hg (C.comp u r) (C.comp v r') hsq) (fun w hw => ⟨C.comp w i', ?_, ?_⟩)
  · -- `w ∘ i' ∘ f = w ∘ g ∘ i = u ∘ r ∘ i = u`.
    refine Eq.trans (C.assoc w i' f) ?_
    refine Eq.trans (congrArg (fun t => C.comp w t) hgi.symm) ?_
    refine Eq.trans (C.assoc w g i).symm ?_
    refine Eq.trans (congrArg (fun t => C.comp t i) hw.left) ?_
    refine Eq.trans (C.assoc u r i) ?_
    exact Eq.trans (congrArg (fun t => C.comp u t) hri) (C.comp_id u)
  · -- `p ∘ w ∘ i' = v ∘ r' ∘ i' = v`.
    refine Eq.trans (C.assoc p w i').symm ?_
    refine Eq.trans (congrArg (fun t => C.comp t i') hw.right) ?_
    refine Eq.trans (C.assoc v r' i') ?_
    exact Eq.trans (congrArg (fun t => C.comp v t) hri') (C.comp_id v)

/-- **Retracts on the right** (blueprint `lem:lifting-retract`, second part): if `p` is a retract
of `q` and `f` has the left lifting property against `q`, it has it against `p`. With the
morphisms `i, r, i', r'` of the retract, a square `(u, v)` to `p` gives the square `(i ∘ u, i' ∘ v)`
to `q`, and the lift `w` of the latter gives the lift `r ∘ w` of the former. -/
theorem HasLift.of_retract_right {A B X Y X' Y' : C.Obj} {f : C.Hom A B} {p : C.Hom X Y}
    {q : C.Hom X' Y'} (h : IsRetract C p q) (hq : HasLift f q) : HasLift f p := by
  obtain ⟨i, r, i', r', hri, hri', hqi, hrq⟩ := h
  intro u v huv
  -- The square to `q`: `q ∘ i ∘ u = i' ∘ p ∘ u = i' ∘ v ∘ f`.
  have hsq : C.comp q (C.comp i u) = C.comp (C.comp i' v) f := by
    refine Eq.trans (C.assoc q i u).symm ?_
    refine Eq.trans (congrArg (fun t => C.comp t u) hqi) ?_
    refine Eq.trans (C.assoc i' p u) ?_
    refine Eq.trans (congrArg (fun t => C.comp i' t) huv) ?_
    exact (C.assoc i' v f).symm
  refine Exists.elim (hq (C.comp i u) (C.comp i' v) hsq) (fun w hw => ⟨C.comp r w, ?_, ?_⟩)
  · -- `r ∘ w ∘ f = r ∘ i ∘ u = u`.
    refine Eq.trans (C.assoc r w f) ?_
    refine Eq.trans (congrArg (fun t => C.comp r t) hw.left) ?_
    refine Eq.trans (C.assoc r i u).symm ?_
    exact Eq.trans (congrArg (fun t => C.comp t u) hri) (C.id_comp u)
  · -- `p ∘ r ∘ w = r' ∘ q ∘ w = r' ∘ i' ∘ v = v`.
    refine Eq.trans (C.assoc p r w).symm ?_
    refine Eq.trans (congrArg (fun t => C.comp t w) hrq.symm) ?_
    refine Eq.trans (C.assoc r' q w) ?_
    refine Eq.trans (congrArg (fun t => C.comp r' t) hw.right) ?_
    refine Eq.trans (C.assoc r' i' v).symm ?_
    exact Eq.trans (congrArg (fun t => C.comp t v) hri') (C.id_comp v)

/-- **The members lie in `Llp(Inj A)`** (blueprint `lem:llp-closure` (a)): every member `A_λ` of
a family `A` has the left lifting property against every `A`-injective morphism, by the
definition of `A`-injective. -/
theorem MorphismFamily.llp_map (A : MorphismFamily C) (l : A.Index) : A.Llp (A.map l) :=
  fun _ hp => hp l

/-- **`Llp(Inj A)` is closed under retracts** (blueprint `lem:llp-closure` (b)): a retract of a
morphism of `Llp(Inj A)` lies in `Llp(Inj A)` (`HasLift.of_retract_left`). -/
theorem MorphismFamily.Llp.of_retract {A : MorphismFamily C} {X Y X' Y' : C.Obj}
    {f : C.Hom X Y} {g : C.Hom X' Y'} (h : IsRetract C f g) (hg : A.Llp g) : A.Llp f :=
  fun p hp => HasLift.of_retract_left h (hg p hp)

/-- **`Inj(A)` is closed under retracts** (blueprint `lem:llp-closure` (c)): a retract of an
`A`-injective morphism is `A`-injective (`HasLift.of_retract_right`). -/
theorem MorphismFamily.Inj.of_retract {A : MorphismFamily C} {X Y X' Y' : C.Obj}
    {p : C.Hom X Y} {q : C.Hom X' Y'} (h : IsRetract C p q) (hq : A.Inj q) : A.Inj p :=
  fun l => HasLift.of_retract_right h (hq l)

/-- **The union of two families** (blueprint `def:family-union`): for families `A` and `B` of
morphisms of `C`, indexed by `Λ` and `Λ'`, the family `A ∪ B` indexed by the disjoint union
`Λ ⊔ Λ'` (the sum type `A.Index ⊕ B.Index`), whose member at `inl λ` is `A_λ` and whose member at
`inr λ'` is `B_λ'`. -/
def MorphismFamily.union (A B : MorphismFamily C) : MorphismFamily C where
  Index := A.Index ⊕ B.Index
  src l := match l with
    | .inl a => A.src a
    | .inr b => B.src b
  tgt l := match l with
    | .inl a => A.tgt a
    | .inr b => B.tgt b
  map l := match l with
    | .inl a => A.map a
    | .inr b => B.map b

/-- **Injectives of a union** (blueprint `lem:injective-union`): for families `A` and `B` of
morphisms of `C`, a morphism `p` is `(A ∪ B)`-injective if and only if it is `A`-injective and
`B`-injective, since the members of `A ∪ B` are those of `A` and those of `B`. -/
theorem MorphismFamily.inj_union_iff (A B : MorphismFamily C) {X Y : C.Obj} (p : C.Hom X Y) :
    (A.union B).Inj p ↔ A.Inj p ∧ B.Inj p :=
  ⟨fun h => ⟨fun a => h (.inl a), fun b => h (.inr b)⟩,
    fun h l => match l with
      | .inl a => h.left a
      | .inr b => h.right b⟩

end HomotopyHypothesis.CategoryTheory
