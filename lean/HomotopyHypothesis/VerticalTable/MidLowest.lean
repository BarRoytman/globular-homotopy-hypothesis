import HomotopyHypothesis.RelativeCylinder.MarkingCylinder
import HomotopyHypothesis.RelativeCylinder.ConjugateDefs

/-!
# The middle cell at a lowest mark

Let `E` be a globular extension with composition operations `O`. This file proves a lemma of the
blueprint section "The top and the folding map" (`sec:verticaltable-folding`), in its subsection on
the middle cells at the lowest marks: `RelCylinder.mid_lowest_src_tgt` (`lem:middle-cell-lowest`).
For a relative cylinder of a marking `S` of a table `T` with datum `(β, θ, μ)` and every lowest
mark `u` of `S`, the middle cell `μ_u` runs from `β(u)` to `θ(u)`. The proof applies
`conjugateUpTo_of_faces_mem` (`RelativeCylinder/ConjugateDefs.lean`, `lem:conjugate-faces-in-sub`):
if every proper face of an `n`-cell `w` of a globular set `W` lies in a sub-presheaf `A`, then the
conjugate of a cell along `w` is that cell.

The proof is that of the blueprint. The statement differs from it in two points of encoding. The
blueprint identifies a cell `e` of `[T]` with its generating cell in `D^T` and writes `β(e)` for its
image; the statement of `RelCylinder.mid_lowest_src_tgt` applies the morphism of generating cells
`tableGen E T` explicitly. A lowest mark is passed as an `ℓ(S)`-cell `u` of `[T]` together with a
proof `hu` that `u` is a mark, so that its dimension is `ℓ(S)` without an equation between
dimensions.

The lemma is used in later files of this folder, for the composability of the values of the folding
map (`FoldingCells.lean`, `FoldingEntries.lean`, `Folding.lean`) and in
`StraighteningCompatible.lean`.

## Background

*Composition operations* `O` on `E` (`CompositionOps`, in `Coherator/CompositionOps.lean`,
`def:composition-operations`) give, in every model `Y` of `E`, the composites `m ∗_j x` and
`x ∗_j m` of a `(j+1)`-cell `m` with a cell `x` of higher dimension and the reversal `m⁻¹` of `m`.
A *sub-presheaf* `A` of `W` (`SubPresheaf`, in `Prerequisites/SubPresheaf.lean`,
`def:sub-presheaf`) is a family of subsets of the sets of cells of `W` closed under restriction;
`A.mem k v` says that the `k`-cell `v` lies in `A`. For `j < n`, a label `ε ∈ {σ, τ}` and an
`n`-cell `w` of `W`, `gsFace W hj ε w` (in `Globular/GlobeFace.lean`, `def:gs-faces`) is the face
`s_j(w)` for `ε = σ` and `t_j(w)` for `ε = τ`.

A *family of middle cells below `n`* (`def:middle-cells`) sends each `k`-cell `v` of `W`
outside `A` with `k < n` to a `(k+1)`-cell `h(v)` of `Y`. For `n ≤ b`, an `n`-cell `w` of `W` and a
`b`-cell `x` of `Y`, the *partial conjugates* `x^{h,w}_{<j}` of `x` along `w` by `h`, for `j ≤ n`
(`conjugateUpTo`, in `RelativeCylinder/ConjugateDefs.lean`, `def:conjugate-along`), are given by
`x^{h,w}_{<0} = x` and `x^{h,w}_{<j+1} = (h(t_j w) ∗_j x^{h,w}_{<j}) ∗_j h(s_j w)⁻¹`, where a factor
over a face of `w` that lies in `A` is left out (`conjLeft`, `conjRight`, `conjStep`,
`def:conjugate-step`). The conjugate `(x)^h` of an `n`-cell `x` along `w` is `x^{h,w}_{<n}`.

A *marking* `S` of a table `T` (`Table.Marking`, in `Tables/Markings.lean`, `def:table-marking`) is
a sub-presheaf `S.cells` of the globular set `[T]` that misses some cell; its *marks* are the cells
of `[T]` outside `S` (`S.IsMark`). The *least mark dimension* `ℓ(S)` (`S.leastDim`,
`def:marking-least-dim`) is the least dimension of a mark, and a *lowest mark* is a mark of
dimension `ℓ(S)`.

A *relative cylinder* `R` of `S` over `E` and `O` (`RelCylinder`, in
`RelativeCylinder/MarkingCylinder.lean`, `def:marking-relative-cylinder`) is a complex over `E`,
whose model is `R.cx.model`, with a cylinder datum `(β, θ, μ)` for `S` in it (`R.datum`, with fields
`bot`, `top` and `mid`; `def:marking-cylinder-datum`), subject to a universal property that this
file does not use. Here `β, θ : D^T → R` are morphisms of models out of the representable
`D^T = tableRep E T`, and `μ_v` is a `(k+1)`-cell of `R` at each mark `v` of dimension `k`, with
`s(μ_v) = (β(v))^μ`, the conjugate along `v` relative to `S`, and `t(μ_v) = θ(v)` (the field
`compatible`, `def:compatible-at`). The morphism of globular sets `tableGen E T` sends each cell
`e` of `[T]` to its generating cell in `D^T`, so that `β(e)` is
`R.datum.bot.app _ ((tableGen E T).app _ e)`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension}

variable {O : CompositionOps E} {T : Table} {S : T.Marking}

/-- **The middle cell at a lowest mark** (blueprint `lem:middle-cell-lowest`). Let `E` be a
globular extension with composition operations `O`, `S` a marking of a table `T`, and `R` a
relative cylinder of `S` over `E` and `O` with datum `(β, θ, μ)`. For every lowest mark `u` of `S`,
`μ_u : β(u) ⇒ θ(u)`, that is, `s(μ_u) = β(u)` and `t(μ_u) = θ(u)`.

The lowest mark is the `ℓ(S)`-cell `u` of `[T]` with the proof `hu` that it is a mark, and `β(u)`,
`θ(u)` are the images under `β` and `θ` of the generating cell `(tableGen E T).app _ u` of `u`. -/
theorem RelCylinder.mid_lowest_src_tgt (R : RelCylinder O S) (u : T.Cells S.leastDim)
    (hu : S.IsMark u) :
    R.cx.model.val.src (R.datum.mid u hu) = R.datum.bot.app _ ((tableGen E T).app _ u) ∧
      R.cx.model.val.tgt (R.datum.mid u hu) = R.datum.top.app _ ((tableGen E T).app _ u) := by
  -- Compatibility of the datum at the mark `u`: `s(μ_u) = (β(u))^μ` and `t(μ_u) = θ(u)`.
  have hc := R.datum.compatible u hu
  refine ⟨Eq.trans hc.left ?_, hc.right⟩
  -- Every proper face of `u` lies in `S` (`lem:marking-enlarged-faces`), so the conjugate is
  -- `β(u)` by `lem:conjugate-faces-in-sub` with `W = [T]`, `A = S`, `w = u` and `j = n = b = ℓ(S)`.
  exact conjugateUpTo_of_faces_mem O T.cellSet S.cells R.cx.model (Nat.le_refl _) (Nat.le_refl _)
    (fun j hj _ ε => S.mem_restrict_of_isLowest ⟨hu, rfl⟩ (Globe.face j _ hj ε) hj) _ _

end HomotopyHypothesis.Model
