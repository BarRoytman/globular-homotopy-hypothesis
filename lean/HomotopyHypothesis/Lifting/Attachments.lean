import HomotopyHypothesis.Lifting.Lifting

/-!
# Attaching cells of a family

This file formalizes the section "Attaching cells of a family" (`sec:lifting-attachments`) of the
blueprint chapter "Lifting properties and the small object argument" (`ch:lifting`): attaching
maps for a family of morphisms and attachments of cells of the family along them
(`MorphismFamily.AttachingMaps`, `MorphismFamily.IsCellAttachment`, `def:family-attachment`),
morphisms out of an attachment (`IsCellAttachment.hom_ext`, `lem:family-attachment-hom-ext`;
`IsCellAttachment.lift`, `def:family-attachment-lift`, with its equations,
`lem:family-attachment-lift`), and the left lifting property of an attachment against the
injectives of the family (`IsCellAttachment.hasLift`, `lem:lifting-attachment`).

An attachment is defined by its universal property, a wide pushout of the members `A_{λ_k}` along
the attaching maps `g_k`; no colimit is constructed. The formalization follows the blueprint.

## Background

Recall from `Lifting.lean` that a family of morphisms `A : MorphismFamily C` has an index set
`A.Index` and members `A.map λ : A.src λ → A.tgt λ` (`def:morphism-family`), that `HasLift f p`
is the lifting property of `f` against `p` (`def:lifting-property`), and that `A.Inj p` says that
`p` has the right lifting property against every member of `A` (`def:injective`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CategoryTheory

universe u

variable {C : Category.{u}}

/-- **Attaching maps** for a family `A` on an object `X` (blueprint `def:family-attachment`): a set
`K` (`Index`), a member `λ_k` of the family (`label k`) and a morphism `g_k : P_{λ_k} → X`
(`map k`) out of its source, for every `k ∈ K`. -/
structure MorphismFamily.AttachingMaps (A : MorphismFamily C) (X : C.Obj) where
  Index : Type
  label : Index → A.Index
  map : (k : Index) → C.Hom (A.src (label k)) X

/-- **Attaching cells of a family** (blueprint `def:family-attachment`). Let `g` be attaching maps
for `A` on `X`, with members `λ_k` and morphisms `g_k`, let `i : X → X'` be a morphism and
`c_k : Q_{λ_k} → X'` morphisms, `k ∈ K`. The morphism `i` attaches `A`-cells to `X` along `g` with
characteristic maps `c` if (1) `c_k ∘ A_{λ_k} = i ∘ g_k` for every `k` (`comm`), and (2) for every
object `Z`, every morphism `φ : X → Z` and every family of morphisms `ψ_k : Q_{λ_k} → Z` with
`ψ_k ∘ A_{λ_k} = φ ∘ g_k` for every `k`, there is exactly one morphism `χ : X' → Z` with
`χ ∘ i = φ` and `χ ∘ c_k = ψ_k` for every `k` (`universal`). -/
structure MorphismFamily.IsCellAttachment (A : MorphismFamily C) {X X' : C.Obj}
    (g : A.AttachingMaps X) (i : C.Hom X X')
    (c : (k : g.Index) → C.Hom (A.tgt (g.label k)) X') : Prop where
  comm : ∀ k : g.Index, C.comp (c k) (A.map (g.label k)) = C.comp i (g.map k)
  universal : ∀ (Z : C.Obj) (φ : C.Hom X Z) (ψ : (k : g.Index) → C.Hom (A.tgt (g.label k)) Z),
    (∀ k : g.Index, C.comp (ψ k) (A.map (g.label k)) = C.comp φ (g.map k)) →
      ∃ χ : C.Hom X' Z, (C.comp χ i = φ ∧ ∀ k : g.Index, C.comp χ (c k) = ψ k) ∧
        ∀ χ' : C.Hom X' Z, (C.comp χ' i = φ ∧ ∀ k : g.Index, C.comp χ' (c k) = ψ k) → χ' = χ

namespace MorphismFamily.IsCellAttachment

variable {A : MorphismFamily C} {X X' : C.Obj} {g : A.AttachingMaps X} {i : C.Hom X X'}
  {c : (k : g.Index) → C.Hom (A.tgt (g.label k)) X'}

/-- **Morphisms out of an attachment are determined by the base and the characteristic maps**
(blueprint `lem:family-attachment-hom-ext`): if `i` attaches `A`-cells along `g` with
characteristic maps `c`, and `χ₁, χ₂ : X' → Z` satisfy `χ₁ ∘ i = χ₂ ∘ i` and `χ₁ ∘ c_k = χ₂ ∘ c_k`
for every `k`, then `χ₁ = χ₂`. Both are the morphism of condition (2) for `φ = χ₁ ∘ i` and
`ψ_k = χ₁ ∘ c_k`, which satisfy its hypothesis by condition (1). -/
theorem hom_ext (h : A.IsCellAttachment g i c) {Z : C.Obj} (χ₁ χ₂ : C.Hom X' Z)
    (hbase : C.comp χ₁ i = C.comp χ₂ i) (hcell : ∀ k : g.Index, C.comp χ₁ (c k) = C.comp χ₂ (c k)) :
    χ₁ = χ₂ := by
  -- The hypothesis of condition (2): `χ₁ ∘ c_k ∘ A_{λ_k} = χ₁ ∘ i ∘ g_k`.
  have hψ : ∀ k : g.Index, C.comp (C.comp χ₁ (c k)) (A.map (g.label k))
      = C.comp (C.comp χ₁ i) (g.map k) := by
    intro k
    refine Eq.trans (C.assoc χ₁ (c k) (A.map (g.label k))) ?_
    refine Eq.trans (congrArg (fun t => C.comp χ₁ t) (h.comm k)) ?_
    exact (C.assoc χ₁ i (g.map k)).symm
  refine Exists.elim (h.universal Z (C.comp χ₁ i) (fun k => C.comp χ₁ (c k)) hψ) (fun χ hχ => ?_)
  refine Eq.trans (hχ.right χ₁ ⟨rfl, fun _ => rfl⟩) ?_
  exact (hχ.right χ₂ ⟨hbase.symm, fun k => (hcell k).symm⟩).symm

/-- **The morphism out of an attachment given by a morphism and characteristic data** (blueprint
`def:family-attachment-lift`): for `φ : X → Z` and `ψ_k : Q_{λ_k} → Z` with
`ψ_k ∘ A_{λ_k} = φ ∘ g_k`, the morphism `χ : X' → Z` of condition (2), chosen from its existence
clause. -/
noncomputable def lift (h : A.IsCellAttachment g i c) (Z : C.Obj) (φ : C.Hom X Z)
    (ψ : (k : g.Index) → C.Hom (A.tgt (g.label k)) Z)
    (hψ : ∀ k : g.Index, C.comp (ψ k) (A.map (g.label k)) = C.comp φ (g.map k)) : C.Hom X' Z :=
  (h.universal Z φ ψ hψ).choose

/-- **The morphism out of an attachment restricts to the given morphism** (blueprint
`lem:family-attachment-lift`, first equation): `lift ∘ i = φ`. -/
theorem lift_comp (h : A.IsCellAttachment g i c) (Z : C.Obj) (φ : C.Hom X Z)
    (ψ : (k : g.Index) → C.Hom (A.tgt (g.label k)) Z)
    (hψ : ∀ k : g.Index, C.comp (ψ k) (A.map (g.label k)) = C.comp φ (g.map k)) :
    C.comp (h.lift Z φ ψ hψ) i = φ :=
  (h.universal Z φ ψ hψ).choose_spec.left.left

/-- **The morphism out of an attachment on the characteristic maps** (blueprint
`lem:family-attachment-lift`, second equation): `lift ∘ c_k = ψ_k` for every `k`. -/
theorem lift_char (h : A.IsCellAttachment g i c) (Z : C.Obj) (φ : C.Hom X Z)
    (ψ : (k : g.Index) → C.Hom (A.tgt (g.label k)) Z)
    (hψ : ∀ k : g.Index, C.comp (ψ k) (A.map (g.label k)) = C.comp φ (g.map k)) (k : g.Index) :
    C.comp (h.lift Z φ ψ hψ) (c k) = ψ k :=
  (h.universal Z φ ψ hψ).choose_spec.left.right k

/-- **An attachment of `A`-cells has the left lifting property against the `A`-injectives**
(blueprint `lem:lifting-attachment`). Let `i : X → X'` attach `A`-cells along `g` with
characteristic maps `c`, and let `p : E → B` be `A`-injective. Then `i` has the left lifting
property against `p`.

Proof. Given a square `(u, v)` from `i` to `p`, each `(u ∘ g_k, v ∘ c_k)` is a square from
`A_{λ_k}` to `p` (condition (1)), with a lift `w_k`. Condition (2) glues `u` and the `w_k` to
`w : X' → E`, and `p ∘ w = v` because both agree after `i` and after every `c_k`
(`IsCellAttachment.hom_ext`). -/
theorem hasLift (h : A.IsCellAttachment g i c) {E B : C.Obj} (p : C.Hom E B) (hp : A.Inj p) :
    HasLift i p := by
  intro u v huv
  -- The square from `A_{λ_k}`: `p ∘ u ∘ g_k = v ∘ i ∘ g_k = v ∘ c_k ∘ A_{λ_k}`.
  have hsq : ∀ k : g.Index, C.comp p (C.comp u (g.map k))
      = C.comp (C.comp v (c k)) (A.map (g.label k)) := by
    intro k
    refine Eq.trans (C.assoc p u (g.map k)).symm ?_
    refine Eq.trans (congrArg (fun t => C.comp t (g.map k)) huv) ?_
    refine Eq.trans (C.assoc v i (g.map k)) ?_
    refine Eq.trans (congrArg (fun t => C.comp v t) (h.comm k).symm) ?_
    exact (C.assoc v (c k) (A.map (g.label k))).symm
  -- Step 1: a lift `w_k` of each square, chosen.
  have hw : ∀ k : g.Index, ∃ w : C.Hom (A.tgt (g.label k)) E,
      C.comp w (A.map (g.label k)) = C.comp u (g.map k) ∧ C.comp p w = C.comp v (c k) :=
    fun k => hp (g.label k) (C.comp u (g.map k)) (C.comp v (c k)) (hsq k)
  let w : (k : g.Index) → C.Hom (A.tgt (g.label k)) E := fun k => (hw k).choose
  -- Step 2: the morphism `χ : X' → E` with `χ ∘ i = u` and `χ ∘ c_k = w_k`.
  refine Exists.elim (h.universal E u w (fun k => (hw k).choose_spec.left)) (fun χ hχ => ?_)
  refine ⟨χ, hχ.left.left, ?_⟩
  -- Step 3: `p ∘ χ = v`, after `i` and after every `c_k`.
  refine h.hom_ext (C.comp p χ) v ?_ (fun k => ?_)
  · exact Eq.trans (C.assoc p χ i) (Eq.trans (congrArg (fun t => C.comp p t) hχ.left.left) huv)
  · refine Eq.trans (C.assoc p χ (c k)) ?_
    refine Eq.trans (congrArg (fun t => C.comp p t) (hχ.left.right k)) ?_
    exact (hw k).choose_spec.right

end MorphismFamily.IsCellAttachment

end HomotopyHypothesis.CategoryTheory
