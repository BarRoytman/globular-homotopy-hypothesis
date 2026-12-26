import HomotopyHypothesis.RelativeCylinder.ConjugateNatural

/-!
# Compatibility along a morphism of globular sets

Let `E` be a globular extension, `O` composition operations on `E` and `Y` a model of `E`. This file
proves that compatibility of middle cells is preserved and reflected by a morphism of globular sets
`p : W' → W` that preserves and reflects the sub-presheaves (`isCompatibleAt_transport_iff`, blueprint
`lem:compatible-transport`, in the subsection "Conjugates under morphisms" of the section
"Conjugates", `sec:relcylinders-conjugates`). The bottoms, the tops and the families on the two sides
are arbitrary graded maps and families; the statement asks only that they agree along `p` at the cell
and, for the families, at its proper faces. Its form for partial families and cylinder data of
pairs is `PairCylDatum.isCompatibleAt_along_iff` (`cor:family-compatible-transport`, in
`PairDatum.lean`).

## Background

Recall from `ConjugateDefs.lean`: a graded map `f : W → Y` (`GradedMap`, `def:graded-map`) sends
each `k`-cell of `W` to a `k`-cell of `Y`; a family of middle cells without bound (`MiddleCells W A Y`,
`def:middle-cells`) sends each `k`-cell `v` of `W` outside the sub-presheaf `A` to a `(k+1)`-cell
`h(v)` of `Y`, as a function of a proof of `v ∉ A`; and `h` is compatible at a `k`-cell `v ∉ A` with
graded maps `f₀`, `f₁` (`IsCompatibleAt`, `def:compatible-at`) if `s(h(v)) = (f₀(v))^h`, the
conjugate along `v` by `h`, and `t(h(v)) = f₁(v)`. A morphism of globular sets `p : W' → W`
(`PresheafHom`) has components `p.app k` commuting with restriction, and `gsFace W' hi ε w'` is the
face `ε_{i,k}^* w'` of a `k`-cell `w'`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension} {O : CompositionOps E}
variable {W : Presheaf Globe.category} {A : SubPresheaf W}

/-- **Compatibility along a morphism of globular sets** (blueprint `lem:compatible-transport`). Let
`O` be composition operations on a globular extension `E` and `Y` a model of `E`. Let `W, W'` be
globular sets, `A` a sub-presheaf of `W`, `A'` a sub-presheaf of `W'`, and `p : W' → W` a morphism of
globular sets such that, for every cell `v` of `W'`, `v ∈ A'` if and only if `p(v) ∈ A` (`hp`). Let
`f₀, f₁ : W → Y` and `f'₀, f'₁ : W' → Y` be graded maps, `h` a family of middle cells without bound
for `A ⊆ W` in `Y` and `h'` one for `A' ⊆ W'` in `Y`. Let `w'` be a `k`-cell of `W'` outside `A'` with
`f'₀(w') = f₀(p(w'))`, `f'₁(w') = f₁(p(w'))` and `h'(w') = h(p(w'))`, and with `h'(v) = h(p(v))` for
every proper face `v` of `w'` outside `A'` (`hface`). Then `h'` is compatible at `w'` with `f'₀`, `f'₁`
if and only if `h` is compatible at `p(w')` with `f₀`, `f₁`.

The terms `fun hm => hw' ((hp k w').mpr hm)` and `fun hm => hv ((hp i _).mpr hm)` are the proofs that
`p(w')` and `p(v)` lie outside `A`, which `h` takes as arguments. -/
theorem isCompatibleAt_transport_iff {W' : Presheaf Globe.category} {A' : SubPresheaf W'}
    (p : PresheafHom W' W) (hp : ∀ (k : Nat) (v : W'.obj k), A'.mem k v ↔ A.mem k (p.app k v))
    {Y : Mod E} {f₀ f₁ : GradedMap W Y} {f'₀ f'₁ : GradedMap W' Y}
    {h : MiddleCells W A Y} {h' : MiddleCells W' A' Y} {k : Nat} (w' : W'.obj k)
    (hw' : ¬ A'.mem k w') (h₀ : f'₀ k w' = f₀ k (p.app k w'))
    (h₁ : f'₁ k w' = f₁ k (p.app k w'))
    (hmid : h' k w' hw' = h k (p.app k w') (fun hm => hw' ((hp k w').mpr hm)))
    (hface : ∀ (i : Nat) (hi : i < k) (ε : Globe.Face) (hv : ¬ A'.mem i (gsFace W' hi ε w')),
      h' i (gsFace W' hi ε w') hv
        = h i (p.app i (gsFace W' hi ε w')) (fun hm => hv ((hp i _).mpr hm))) :
    IsCompatibleAt O W' A' f'₀ f'₁ h' w' hw' ↔
      IsCompatibleAt O W A f₀ f₁ h (p.app k w') (fun hm => hw' ((hp k w').mpr hm)) := by
  -- The conjugate of `f'₀(w') = f₀(p(w'))` along `w'` by `h'` is its conjugate by `h ∘ p`, the two
  -- families agreeing at the proper faces of `w'` outside `A'` (`lem:conjugate-congr`), and that is the
  -- conjugate along `p(w')` by `h` (`lem:conjugate-transport`).
  have hconj : conjugate O W' A' Y w' (f'₀ k w') (fun i _ => h' i)
      = conjugate O W A Y (p.app k w') (f₀ k (p.app k w')) (fun i _ => h i) := by
    rw [h₀]
    refine Eq.trans (conjugateUpTo_congr (O := O) Y (Nat.le_refl k) w' (f₀ k (p.app k w'))
      (h := fun i _ => h' i)
      (h' := fun i _ v hv => h i (p.app i v) (fun hm => hv ((hp i v).mpr hm)))
      (fun i hi ε hv => hface i hi ε hv) k (Nat.le_refl k)) ?_
    exact conjugateUpTo_transport (O := O) p hp Y (Nat.le_refl k) w' (f₀ k (p.app k w'))
      (fun i _ => h i) k (Nat.le_refl k)
  -- The middle cells at `w'` and at `p(w')` are equal, and so are the tops there.
  constructor
  · intro hc
    exact ⟨Eq.trans (congrArg Y.val.src hmid.symm) (Eq.trans hc.1 hconj),
      Eq.trans (congrArg Y.val.tgt hmid.symm) (Eq.trans hc.2 h₁)⟩
  · intro hc
    exact ⟨Eq.trans (congrArg Y.val.src hmid) (Eq.trans hc.1 hconj.symm),
      Eq.trans (congrArg Y.val.tgt hmid) (Eq.trans hc.2 h₁.symm)⟩

end HomotopyHypothesis.Model
