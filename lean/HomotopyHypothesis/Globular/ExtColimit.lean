import HomotopyHypothesis.Globular.ExtColimTables
import HomotopyHypothesis.Globular.ExtColimUniversal

/-!
# Colimits of diagrams of globular extensions

This file completes the blueprint section "Colimits of diagrams of globular extensions"
(`sec:ext-colimits`) for diagrams over a directed set: the colimit category as a globular extension
(blueprint `def:ext-colim-extension`, `lem:ext-colim-leg-globes`), the cocone of its legs (blueprint
`def:ext-colim-cocone`), underlying functors that form a colimit of the underlying categories
(blueprint `def:underlying-colimit`, `lem:ext-colimit-of-underlying`), and the two theorems
`thm:ext-colimit-exists` and `thm:ext-colimit-underlying`. The chain form, `thm:chain-ext-colimit`,
is proved in `Globular/ExtColimChain.lean`.

Let `I` be a directed set and `E` a diagram of globular extensions over `I`, with stages `E_i` and
morphisms `F_{ij} : E_i → E_j` for `i ≤ j`, and let `i₀` be the element of `I` chosen from its
nonemptiness. The colimit category `L_∞`, with its legs `λ_i : E_i → L_∞`
(`Globular/ExtColimCategory.lean`), is a globular extension with the functor `λ_{i₀} ∘ ι_{E_{i₀}}`
from the globes (`ExtColim.extension`). Every leg carries the globes of its stage to those of `L_∞`:
`λ_i ∘ ι_{E_i} = λ_{i₀} ∘ ι_{E_{i₀}}` (`ExtColim.leg_incl`), so the choice of `i₀` does not matter.
The legs are morphisms of globular extensions (`ExtColim.legExt`), and they form a cocone under `E`
in the category of globular extensions (`ExtColim.cocone`).

The theorems do not mention the construction, and later sections use only them (blueprint
`rem:ext-colim-local`): a cocone whose underlying functors form a colimit of the underlying
categories is a colimit cocone in the category of globular extensions, by a proof that uses no
construction (`isColimit_of_isUnderlyingColimit`); `E` has a colimit cocone
(`exists_isColimit_extCat`), the cocone of the legs (`ExtColim.cocone_isColimit`); and a cocone
under `E` is a colimit cocone if and only if its underlying functors form a colimit of the
underlying categories (`isColimit_iff_isUnderlyingColimit`). The proofs are those of the blueprint.

## Background

Recall from `Globular/Extension.lean` that a globular extension `E'` (`GlobularExtension`, blueprint
`def:globular-extension`) has an underlying small category `E'.cat` and a functor `E'.incl` from the
globes, `ι_{E'}`, such that every table diagram `ι_{E'} ∘ Δ_T` has a colimit cocone; that a morphism
of globular extensions `F : E' → E''` (`GlobularFunctor`, blueprint `def:globular-functor`) has an
underlying functor `F.functor`, which commutes with the functors from the globes (`F.globes`) and
carries colimit cocones under table diagrams to colimit cocones (`F.preserves`); and that `extCat`
is the category of globular extensions (blueprint `def:ext-cat`). The diagram `E` is a functor
`S : O.cat → extCat` from the category of the directed set `I` (`Prerequisites/Directed.lean`):
`S.obj i` is `E_i`, `S.map ⟨h⟩`, for a proof `h` of `i ≤ j` (`O.le i j`), is `F_{ij}`, and `O.base`
is `i₀`. Recall from `Prerequisites/Colimit.lean` that a cocone `d : Cocone S` has a vertex `d.pt`
and legs `d.leg i : E_i → d.pt`, here morphisms of globular extensions, and that `IsColimit d` says
that it is a colimit cocone (blueprint `def:colimit`); and from `Prerequisites/Iso.lean` that an
isomorphism `e` of globular extensions (`Iso (C := extCat)`, blueprint `def:iso`) has a morphism
`e.hom` and an inverse `e.inv`. From the construction, `cat S` is the category `L_∞` and `leg S i`
the leg `λ_i`, a functor.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open HomotopyHypothesis.CategoryTheory

variable {I : Type} {O : DirectedOrder I} (S : Functor O.cat extCat)

namespace ExtColim

/-! ### The colimit as a globular extension, and the cocone of its legs -/

/-- The colimit category as a globular extension (blueprint `def:ext-colim-extension`): for a
diagram `E` of globular extensions over a directed set `I`, with chosen index `i₀`, the globular
extension `L_∞` whose underlying small category is the colimit category (blueprint
`def:ext-colim-category`) and whose functor from the globes is `λ_{i₀} ∘ ι_{E_{i₀}}`. Every table
diagram has a colimit cocone: for a table `T`, the image under `λ_{i₀}` of a colimit cocone under
`ι_{E_{i₀}} ∘ Δ_T` in `E_{i₀}` (blueprint `lem:ext-colim-leg-tables`). By blueprint
`lem:ext-colim-leg-globes` the functor from the globes is also `λ_i ∘ ι_{E_i}` for every index `i`,
so the choice of `i₀` does not matter. -/
noncomputable def extension : GlobularExtension where
  cat := cat S
  incl := Functor.comp (leg S O.base) (S.obj O.base).incl
  table_colimit T :=
    Exists.elim ((S.obj O.base).table_colimit T) (fun c hc =>
      ⟨Cocone.map (leg S O.base) c, leg_isColimit S O.base T hc⟩)

/-- The underlying category of the colimit as a globular extension is the colimit category
(blueprint `def:ext-colim-extension`): for a diagram `E` of globular extensions over a directed set
`I`, the underlying small category of `L_∞` is `cat S` (unfolding equation, by `rfl`; no blueprint
node of its own). -/
theorem extension_cat : (extension S).cat = cat S := rfl

/-- The functor from the globes of the colimit as a globular extension (blueprint
`def:ext-colim-extension`): for a diagram `E` of globular extensions over a directed set `I`, with
chosen index `i₀`, the functor from the globes of `L_∞` is `λ_{i₀} ∘ ι_{E_{i₀}}` (unfolding
equation, by `rfl`; no blueprint node of its own). -/
theorem extension_incl :
    (extension S).incl = Functor.comp (leg S O.base) (S.obj O.base).incl := rfl

/-- Every leg carries the globes of its stage to the globes of the colimit (blueprint
`lem:ext-colim-leg-globes`): for a diagram `E` of globular extensions over a directed set `I`, with
chosen index `i₀`, and an index `i`, `λ_i ∘ ι_{E_i} = λ_{i₀} ∘ ι_{E_{i₀}}`, the functor from the
globes of `L_∞`. Take an upper bound `k` of `i` and `i₀`. Then
`λ_i ∘ ι_{E_i} = λ_k ∘ F_{ik} ∘ ι_{E_i} = λ_k ∘ ι_{E_k}`, by blueprint `lem:ext-colim-leg-cocone`
and because `F_{ik}` commutes with the functors from the globes (blueprint `def:globular-functor`),
and likewise `λ_{i₀} ∘ ι_{E_{i₀}} = λ_k ∘ ι_{E_k}`. -/
theorem leg_incl (i : I) : Functor.comp (leg S i) (S.obj i).incl = (extension S).incl := by
  obtain ⟨k, hik, hbk⟩ := O.upper i O.base
  have h₁ : Functor.comp (leg S i) (S.obj i).incl = Functor.comp (leg S k) (S.obj k).incl := by
    have s₁ : Functor.comp (leg S i) (S.obj i).incl
        = Functor.comp (Functor.comp (leg S k) (transition S hik)) (S.obj i).incl :=
      congrArg (fun G => Functor.comp G (S.obj i).incl) (leg_comp_transition S hik).symm
    have s₂ : Functor.comp (leg S k) (Functor.comp (transition S hik) (S.obj i).incl)
        = Functor.comp (leg S k) (S.obj k).incl :=
      congrArg (fun G => Functor.comp (leg S k) G) (S.map (X := i) (Y := k) ⟨hik⟩).globes
    exact s₁.trans s₂
  have h₂ : Functor.comp (leg S O.base) (S.obj O.base).incl
      = Functor.comp (leg S k) (S.obj k).incl := by
    have s₁ : Functor.comp (leg S O.base) (S.obj O.base).incl
        = Functor.comp (Functor.comp (leg S k) (transition S hbk)) (S.obj O.base).incl :=
      congrArg (fun G => Functor.comp G (S.obj O.base).incl) (leg_comp_transition S hbk).symm
    have s₂ : Functor.comp (leg S k) (Functor.comp (transition S hbk) (S.obj O.base).incl)
        = Functor.comp (leg S k) (S.obj k).incl :=
      congrArg (fun G => Functor.comp (leg S k) G) (S.map (X := O.base) (Y := k) ⟨hbk⟩).globes
    exact s₁.trans s₂
  exact h₁.trans h₂.symm

/-- The legs as morphisms of globular extensions (blueprint `def:ext-colim-cocone`): for a diagram
`E` of globular extensions over a directed set `I` and an index `i`, the leg `λ_i : E_i → L_∞`
(blueprint `def:ext-colim-leg`) as a morphism of globular extensions. It commutes with the functors
from the globes (blueprint `lem:ext-colim-leg-globes`) and carries colimit cocones of table diagrams
to colimit cocones (blueprint `lem:ext-colim-leg-tables`). -/
noncomputable def legExt (i : I) : GlobularFunctor (S.obj i) (extension S) where
  functor := leg S i
  globes := leg_incl S i
  preserves _ _ hc := leg_isColimit S _ _ hc

/-- The underlying functor of a leg as a morphism of globular extensions is the leg (blueprint
`def:ext-colim-cocone`): for a diagram `E` of globular extensions over a directed set `I` and an
index `i`, the underlying functor of `λ_i` as a morphism of globular extensions is the leg
`λ_i : E_i → L_∞` (unfolding equation, by `rfl`; no blueprint node of its own). -/
theorem legExt_functor (i : I) : (legExt S i).functor = leg S i := rfl

/-- The cocone of the legs in the category of globular extensions (blueprint
`def:ext-colim-cocone`): for a diagram `E` of globular extensions over a directed set `I`, the
cocone under `E` with vertex `L_∞` and legs the morphisms of globular extensions `λ_i`. The cocone
equations `λ_j ∘ F_{ij} = λ_i` for `i ≤ j` hold for the underlying functors (blueprint
`lem:ext-colim-leg-cocone`), and a morphism of globular extensions is determined by its underlying
functor (blueprint `rem:strict-morphisms`). -/
noncomputable def cocone : Cocone S where
  pt := extension S
  leg := legExt S
  leg_comp f := GlobularFunctor.ext (leg_comp_transition S f.down)

/-- The vertex of the cocone of the legs is the colimit as a globular extension (blueprint
`def:ext-colim-cocone`): for a diagram `E` of globular extensions over a directed set `I`, the
vertex of the cocone of the legs is `L_∞` (unfolding equation, by `rfl`; no blueprint node of its
own). -/
theorem cocone_pt : (cocone S).pt = extension S := rfl

/-- The legs of the cocone of the legs (blueprint `def:ext-colim-cocone`): for a diagram `E` of
globular extensions over a directed set `I` and an index `i`, the leg at `i` of the cocone of the
legs is `λ_i` as a morphism of globular extensions (unfolding equation, by `rfl`; no blueprint node
of its own). -/
theorem cocone_leg (i : I) : (cocone S).leg i = legExt S i := rfl

end ExtColim

/-! ### Underlying colimits -/

/-- The underlying functors of a cocone form a colimit of the underlying categories (blueprint
`def:underlying-colimit`): for a directed set `I`, a diagram `E` of globular extensions over `I`
(stages `E_i`, morphisms `F_{ij} : E_i → E_j` for `i ≤ j`) and a cocone `λ` under `E` in the
category of globular extensions with vertex `L`, the underlying functors of `λ` form a colimit of
the underlying categories if for every small category `D` and all functors `μ_i : E_i → D`, one for
each `i ∈ I`, with `μ_j ∘ F_{ij} = μ_i` for all `i ≤ j`, there is exactly one functor `u : L → D`
with `u ∘ λ_i = μ_i` for every `i`. Here `F_{ij}` and `λ_i` stand for their underlying functors
(`(S.map ⟨h⟩).functor` and `(d.leg i).functor`). The definition does not mention the construction of
this section, and no category of small categories enters it. -/
def IsUnderlyingColimit (d : Cocone S) : Prop :=
  ∀ (D : SmallCategory) (μ : (i : I) → Functor (S.obj i).cat D),
    (∀ {i j : I} (h : O.le i j), Functor.comp (μ j) (S.map (X := i) (Y := j) ⟨h⟩).functor = μ i) →
      ∃ u : Functor d.pt.cat D, (∀ i : I, Functor.comp u (d.leg i).functor = μ i) ∧
        ∀ u' : Functor d.pt.cat D, (∀ i : I, Functor.comp u' (d.leg i).functor = μ i) → u' = u

/-- The definition of an underlying colimit, unfolded (blueprint `def:underlying-colimit`): for a
directed set `I`, a diagram `E` of globular extensions over `I` and a cocone `λ` under `E` with
vertex `L`, the underlying functors of `λ` form a colimit of the underlying categories exactly when
for every small category `D` and all functors `μ_i : E_i → D` with `μ_j ∘ F_{ij} = μ_i` for all
`i ≤ j`, some functor `u : L → D` has `u ∘ λ_i = μ_i` for every `i`, and every functor with this
property is `u` (unfolding equation, by `Iff.rfl`; no blueprint node of its own). -/
theorem isUnderlyingColimit_def (d : Cocone S) :
    IsUnderlyingColimit S d ↔ ∀ (D : SmallCategory) (μ : (i : I) → Functor (S.obj i).cat D),
      (∀ {i j : I} (h : O.le i j),
        Functor.comp (μ j) (S.map (X := i) (Y := j) ⟨h⟩).functor = μ i) →
        ∃ u : Functor d.pt.cat D, (∀ i : I, Functor.comp u (d.leg i).functor = μ i) ∧
          ∀ u' : Functor d.pt.cat D, (∀ i : I, Functor.comp u' (d.leg i).functor = μ i) → u' = u :=
  Iff.rfl

/-- An underlying colimit is a colimit in the category of globular extensions (blueprint
`lem:ext-colimit-of-underlying`): for a directed set `I`, a diagram `E` of globular extensions over
`I` and a cocone `λ` under `E` in the category of globular extensions with vertex `L`, if the
underlying functors of `λ` form a colimit of the underlying categories (blueprint
`def:underlying-colimit`), then `λ` is a colimit cocone (blueprint `def:colimit`). No construction
is used. For a cocone `μ` with vertex `W`, let `u : L → W` be the functor that blueprint
`def:underlying-colimit` gives for the underlying functors of the legs `μ_i`. Globes:
`u ∘ ι_L = u ∘ λ_{i₀} ∘ ι_{E_{i₀}} = μ_{i₀} ∘ ι_{E_{i₀}} = ι_W`, for the chosen index `i₀` of `I`.
Tables: for a table `T` and a colimit cocone `c₀` under `ι_{E_{i₀}} ∘ Δ_T`, the image `λ_{i₀}(c₀)`
is a colimit cocone under `ι_L ∘ Δ_T` (blueprint `def:globular-functor`), and `u` carries it to
`μ_{i₀}(c₀)`, a colimit cocone; so `u` carries every colimit cocone of that diagram to a colimit
cocone (blueprint `lem:colimit-map-of-map`). So `u` underlies a morphism of globular extensions
`L → W` with `u ∘ λ_i = μ_i`, and it is the only one, since a morphism of globular extensions is
determined by its underlying functor (blueprint `rem:strict-morphisms`). -/
theorem isColimit_of_isUnderlyingColimit {d : Cocone S} (hd : IsUnderlyingColimit S d) :
    IsColimit d := by
  intro e
  -- Step 1 of the blueprint proof: the functor `u` of `def:underlying-colimit` for the underlying
  -- functors of the legs of `e`, which are compatible with the `F_{ij}` because `e` is a cocone.
  obtain ⟨u, hu, huniq⟩ := hd e.pt.cat (fun i => (e.leg i).functor)
    (fun {i j} h => congrArg GlobularFunctor.functor (e.leg_comp (X := i) (Y := j) ⟨h⟩))
  -- Step 2: globes.
  have hglobes : Functor.comp u d.pt.incl = e.pt.incl := by
    have s₁ : Functor.comp u d.pt.incl
        = Functor.comp u (Functor.comp (d.leg O.base).functor (S.obj O.base).incl) :=
      congrArg (fun G => Functor.comp u G) (d.leg O.base).globes.symm
    have s₂ : Functor.comp (Functor.comp u (d.leg O.base).functor) (S.obj O.base).incl
        = Functor.comp (e.leg O.base).functor (S.obj O.base).incl :=
      congrArg (fun G => Functor.comp G (S.obj O.base).incl) (hu O.base)
    exact s₁.trans (s₂.trans (e.leg O.base).globes)
  -- Step 3: tables. The functor from the globes of the vertex is first replaced by
  -- `λ_{i₀} ∘ ι_{E_{i₀}}`, by substitution along condition (1) for `λ_{i₀}`.
  have key : ∀ (ι : Functor Globe.category d.pt.cat),
      Functor.comp (d.leg O.base).functor (S.obj O.base).incl = ι →
        ∀ (T : Table) (c : Cocone (Functor.comp ι T.functor)), IsColimit c →
          IsColimit (Cocone.map u c) := by
    intro ι hι
    subst hι
    intro T c hc
    obtain ⟨c₀, hc₀⟩ := (S.obj O.base).table_colimit T
    have h₁ : IsColimit (Cocone.map (d.leg O.base).functor c₀) :=
      (d.leg O.base).preserves T c₀ hc₀
    have h₂ : IsColimit (Cocone.map (Functor.comp u (d.leg O.base).functor) c₀) :=
      Eq.subst (motive := fun G => IsColimit (Cocone.map G c₀)) (hu O.base).symm
        ((e.leg O.base).preserves T c₀ hc₀)
    exact IsColimit.map_of_map u (Cocone.map (d.leg O.base).functor c₀) c h₁ hc h₂
  -- Step 4: `u` is a morphism of globular extensions, and the only mediating one.
  let m : GlobularFunctor d.pt e.pt :=
    { functor := u, globes := hglobes, preserves := key d.pt.incl (d.leg O.base).globes }
  refine ⟨m, fun i => GlobularFunctor.ext (hu i), fun m' hm' => GlobularFunctor.ext ?_⟩
  exact huniq m'.functor (fun i => congrArg GlobularFunctor.functor (hm' i))

/-! ### Existence and characterization -/

/-- The cocone of the legs is a colimit cocone (used in the proofs of blueprint
`thm:ext-colimit-exists` and `thm:ext-colimit-underlying`; no node of its own): for a diagram `E`
of globular extensions over a directed set `I`, the cocone of the legs `λ_i : E_i → L_∞` is a
colimit cocone in the category of globular extensions. Its underlying functors form a colimit of
the underlying categories by the universal property of `L_∞` among small categories (blueprint
`lem:ext-colim-universal`), so it is a colimit cocone by blueprint
`lem:ext-colimit-of-underlying`. -/
theorem ExtColim.cocone_isColimit : IsColimit (ExtColim.cocone S) :=
  isColimit_of_isUnderlyingColimit S (fun D μ hμ => ExtColim.exists_unique_desc S D μ hμ)

/-- Colimits of diagrams of globular extensions exist (blueprint `thm:ext-colimit-exists`): for a
directed set `I` and a diagram `E` of globular extensions over `I`, there is a colimit cocone under
`E` in the category of globular extensions. The cocone of the legs of the colimit category `L_∞`
(blueprint `def:ext-colim-extension`) is one (`ExtColim.cocone_isColimit`). -/
theorem exists_isColimit_extCat : ∃ d : Cocone S, IsColimit d :=
  ⟨ExtColim.cocone S, ExtColim.cocone_isColimit S⟩

/-- Every colimit cocone is isomorphic to the cocone of the legs, compatibly with the legs (Step 1
of the proof of blueprint `thm:ext-colimit-underlying`; no node of its own): for a diagram `E` of
globular extensions over a directed set `I` and a colimit cocone `λ` under `E` in the category of
globular extensions with vertex `L`, there is an isomorphism `e : L_∞ ≅ L` of globular extensions
with `e ∘ λ^∞_i = λ_i` for every `i`, where `λ^∞_i : E_i → L_∞` are the legs of the colimit
category. By blueprint `lem:colimit-unique`, as both cocones are colimit cocones
(`ExtColim.cocone_isColimit`). -/
theorem ExtColim.exists_iso {d : Cocone S} (hd : IsColimit d) :
    ∃ e : Iso (C := extCat) (ExtColim.extension S) d.pt,
      ∀ i : I, GlobularFunctor.comp e.hom (ExtColim.legExt S i) = d.leg i :=
  IsColimit.exists_iso_leg (ExtColim.cocone_isColimit S) hd

/-- Colimits of diagrams of globular extensions are computed by the colimit of the underlying
categories (blueprint `thm:ext-colimit-underlying`): for a directed set `I`, a diagram `E` of
globular extensions over `I` and a cocone `λ` under `E` in the category of globular extensions, `λ`
is a colimit cocone if and only if its underlying functors form a colimit of the underlying
categories (blueprint `def:underlying-colimit`). (⇐) is blueprint `lem:ext-colimit-of-underlying`.
(⇒) The vertex `L` of `λ` is isomorphic to the colimit `L_∞` by an isomorphism `e : L_∞ ≅ L` of
globular extensions with `e ∘ λ^∞_i = λ_i` for every `i` (blueprint `lem:colimit-unique`), and the
universal property of `L_∞` among small categories (blueprint `lem:ext-colim-universal`) carries
along `e`. For functors `μ_i : E_i → D` as in blueprint `def:underlying-colimit`, let
`u_∞ : L_∞ → D` be the mediating functor; then `u_∞ ∘ e⁻¹ ∘ λ_i = u_∞ ∘ λ^∞_i = μ_i`, and if
`u' ∘ λ_i = μ_i` for every `i`, then `u' ∘ e` mediates for the legs of `L_∞`, so `u' ∘ e = u_∞` and
`u' = u_∞ ∘ e⁻¹`. -/
theorem isColimit_iff_isUnderlyingColimit (d : Cocone S) :
    IsColimit d ↔ IsUnderlyingColimit S d := by
  refine ⟨fun hd => ?_, isColimit_of_isUnderlyingColimit S⟩
  -- Step 1 of the blueprint proof of (⇒): the isomorphism `e : L_∞ ≅ L`, compatible with the
  -- legs, read on the underlying functors.
  obtain ⟨e, he⟩ := ExtColim.exists_iso S hd
  have hhom : ∀ i : I, Functor.comp e.hom.functor (ExtColim.leg S i) = (d.leg i).functor :=
    fun i => congrArg GlobularFunctor.functor (he i)
  have hinv_hom : Functor.comp e.inv.functor e.hom.functor = Functor.id (ExtColim.cat S) :=
    congrArg GlobularFunctor.functor e.inv_hom
  have hhom_inv : Functor.comp e.hom.functor e.inv.functor = Functor.id d.pt.cat :=
    congrArg GlobularFunctor.functor e.hom_inv
  have hinv : ∀ i : I, Functor.comp e.inv.functor (d.leg i).functor = ExtColim.leg S i := by
    intro i
    have s₁ : Functor.comp e.inv.functor (d.leg i).functor
        = Functor.comp e.inv.functor (Functor.comp e.hom.functor (ExtColim.leg S i)) :=
      congrArg (fun G => Functor.comp e.inv.functor G) (hhom i).symm
    have s₂ : Functor.comp (Functor.comp e.inv.functor e.hom.functor) (ExtColim.leg S i)
        = Functor.comp (Functor.id (ExtColim.cat S)) (ExtColim.leg S i) :=
      congrArg (fun G => Functor.comp G (ExtColim.leg S i)) hinv_hom
    exact s₁.trans s₂
  -- Step 2: the universal property of `L_∞` among small categories, carried along `e`.
  intro D μ hμ
  obtain ⟨u, hu, huniq⟩ := ExtColim.exists_unique_desc S D μ hμ
  refine ⟨Functor.comp u e.inv.functor, fun i => ?_, fun u' hu' => ?_⟩
  · have s : Functor.comp u (Functor.comp e.inv.functor (d.leg i).functor)
        = Functor.comp u (ExtColim.leg S i) :=
      congrArg (fun G => Functor.comp u G) (hinv i)
    exact s.trans (hu i)
  · have hu'e : Functor.comp u' e.hom.functor = u := by
      refine huniq _ (fun i => ?_)
      have s : Functor.comp u' (Functor.comp e.hom.functor (ExtColim.leg S i))
          = Functor.comp u' (d.leg i).functor :=
        congrArg (fun G => Functor.comp u' G) (hhom i)
      exact s.trans (hu' i)
    have s₁ : u' = Functor.comp u' (Functor.comp e.hom.functor e.inv.functor) :=
      (congrArg (fun G => Functor.comp u' G) hhom_inv).symm
    have s₂ : Functor.comp (Functor.comp u' e.hom.functor) e.inv.functor
        = Functor.comp u e.inv.functor :=
      congrArg (fun G => Functor.comp G e.inv.functor) hu'e
    exact s₁.trans s₂

end HomotopyHypothesis.Globular
