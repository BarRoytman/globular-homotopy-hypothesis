import HomotopyHypothesis.Globular.TableCocone
import HomotopyHypothesis.Models.Submodel

/-!
# Elements at the vertex of a cocone of a table, read along the long legs

This file formalizes lem:element-ext-long, in the section "Models" of the blueprint chapter on
models (chapter/models/models.tex), and lem:amalgamation-closed-long, in the section "Submodels
and closure under amalgamation" (chapter/models/submodels.tex), after def:submodel.

Let `E` be a globular extension, `T` a table of width `k` and `c` a cocone under `ι ∘ Δ_T` with
vertex `Z`. The zigzag of `T` has the long vertices `L_0, …, L_k` and the short vertices
`S_0, …, S_{k-1}`, and the legs `c_{L_j}` are the long legs. A short leg is a long leg followed by
a face of a globe, `c_{S_j} = c_{L_j} ∘ ι(σ_{T(S_j), T(L_j)})` (lem:cocone-short-leg). For a
presheaf `X` on `E` and `x ∈ X(Z)` this reads
`c_{S_j}^* x = ι(σ_{T(S_j), T(L_j)})^*(c_{L_j}^* x)` (`restrict_cocone_leg_left`). So the
restrictions of `x` along the long legs determine its restrictions along all the legs, and two
conditions on all the legs need only the long ones:
* if `X` sends `c` to a limit, an element of `X(Z)` is determined by its restrictions along the
  long legs (lem:element-ext-long, `sendsToLimit_ext_long`); this is the element form of
  lem:hom-ext-long, which is its case for a representable presheaf;
* if `c` is a colimit cocone and `S` is a sub-presheaf of `X` closed under amalgamation in `X`, an
  element of `X(Z)` lies in `S` as soon as its restrictions along the long legs do
  (lem:amalgamation-closed-long, `IsClosedUnderAmalgamation.mem_of_long`).

Both are used for the terms of the chapter on normal forms (`NormalForm/CellTerms.lean`), whose
nodes have one child for each long vertex of the zigzag of a table: the first shows that a term
has at most one value (thm:cell-terms, part (1)), the second that the node built for a generated
cell has a child that is not an old leaf (thm:cell-terms, part (2), existence). The second is also
used for the submodels of the chapter on coherators (`Coherator/CompositesSubmodels.lean`). The
element reading of lem:cocone-short-leg is used again, at the short vertices, for the support of a
cell through a term (thm:support-terms, `Supports/SupportTerms.lean`).

## Background

Recall from `Prerequisites/PresheafLimit.lean` that a presheaf `X` sends a cocone `c` to a limit
(`X.SendsToLimit c`, def:sends-to-limit) when every compatible family over the diagram is the
family of restrictions `c_v^* x` of exactly one element `x` at the vertex; then two elements at the
vertex with the same restrictions along every leg are equal (`SendsToLimit.ext`,
lem:sends-to-limit-ext). Recall from `Models/Submodel.lean` that a sub-presheaf `S` of `X` is
closed under amalgamation in `X` (`IsClosedUnderAmalgamation X S`, def:submodel) when for every
table `T`, every colimit cocone `c` under `ι ∘ Δ_T` and every `x ∈ X(|c|)`, if `c_v^* x ∈ S` for
every vertex `v` of the zigzag of `T`, then `x ∈ S`. (The letter `S` for a sub-presheaf is
unrelated to the short vertices `S_j`.)

In Lean, `X.restrict f x` is the restriction `f^* x` of `x` along a morphism `f`. The long vertex
`L_j` is `Sum.inl j` for `j : Fin (k + 1)`, and the short vertex `S_j` is `Sum.inr j` for
`j : Fin k`; for such `j`, the long vertex `L_j` on the left of `S_j` is `Sum.inl j.castSucc`, the
number `j` read in `Fin (k + 1)`. The face `Δ_T(λ_j) = σ_{T(S_j), T(L_j)}` of the edge
`λ_j : S_j → L_j` is `T.edgeHom (Zigzag.Edge.left j)` (def:table-path-map).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

/-- The reading of lem:cocone-short-leg on elements; no blueprint node of its own, used in the
proofs of lem:element-ext-long, lem:amalgamation-closed-long and thm:support-terms. Let `E` be a
globular extension, `X` a presheaf on `E`, `T` a table of width `k`, `d` a cocone under `ι ∘ Δ_T`
with vertex `|d|`, `j < k` and `x ∈ X(|d|)`. Then
`d_{S_j}^* x = ι(σ_{T(S_j), T(L_j)})^*(d_{L_j}^* x)`: the restriction of `x` along the leg at the
short vertex `S_j` is the source face of its restriction along the leg at the long vertex `L_j`.
Indeed `d_{S_j} = d_{L_j} ∘ ι(σ_{T(S_j), T(L_j)})` (lem:cocone-short-leg), and restriction along a
composite is the composite of the restrictions. -/
theorem restrict_cocone_leg_left {E : GlobularExtension} (X : Presheaf E.cat) {T : Table}
    (d : Cocone (Functor.comp E.incl T.functor)) (j : Fin T.width) (x : X.obj d.pt) :
    X.restrict (d.leg (Sum.inr j)) x
      = X.restrict (E.incl.map (T.edgeHom (Zigzag.Edge.left j)))
          (X.restrict (d.leg (Sum.inl j.castSucc)) x) := by
  have hleg : E.cat.comp (d.leg (Sum.inl j.castSucc))
      (E.incl.map (T.edgeHom (Zigzag.Edge.left j))) = d.leg (Sum.inr j) :=
    cocone_leg_left E.incl T d j
  have hrestrict : X.restrict (d.leg (Sum.inr j)) x
      = X.restrict (E.cat.comp (d.leg (Sum.inl j.castSucc))
          (E.incl.map (T.edgeHom (Zigzag.Edge.left j)))) x :=
    congrArg (fun f => X.restrict f x) hleg.symm
  have hcomp : X.restrict (E.cat.comp (d.leg (Sum.inl j.castSucc))
      (E.incl.map (T.edgeHom (Zigzag.Edge.left j)))) x
      = X.restrict (E.incl.map (T.edgeHom (Zigzag.Edge.left j)))
          (X.restrict (d.leg (Sum.inl j.castSucc)) x) :=
    X.restrict_comp (d.leg (Sum.inl j.castSucc)) (E.incl.map (T.edgeHom (Zigzag.Edge.left j))) x
  exact Eq.trans hrestrict hcomp

/-- Elements at the vertex are determined by the long legs (blueprint lem:element-ext-long). Let
`E` be a globular extension, `X` a presheaf on `E`, `T` a table of width `k`, `c` a cocone under
`ι ∘ Δ_T` with vertex `Z` such that `X` sends `c` to a limit (def:sends-to-limit), and
`x, x' ∈ X(Z)` with `c_{L_j}^* x = c_{L_j}^* x'` for every `j ≤ k`. Then `x = x'`. No colimit
property of `c` is assumed.

By lem:sends-to-limit-ext it suffices that `c_v^* x = c_v^* x'` at every vertex `v` of the zigzag.
At a long vertex this is the hypothesis. At a short vertex `S_j`, both restrictions are the
restrictions along the face `σ = σ_{T(S_j), T(L_j)}` of the restrictions along the long leg
`c_{L_j}` (`restrict_cocone_leg_left`), and the latter agree. -/
theorem sendsToLimit_ext_long {E : GlobularExtension} {X : Presheaf E.cat} {T : Table}
    {c : Cocone (Functor.comp E.incl T.functor)} (h : X.SendsToLimit c) (x x' : X.obj c.pt)
    (hxx : ∀ j : Fin (T.width + 1),
      X.restrict (c.leg (Sum.inl j)) x = X.restrict (c.leg (Sum.inl j)) x') : x = x' := by
  refine h.ext x x' (fun v => ?_)
  cases v with
  | inl j => exact hxx j
  | inr j =>
    have hx : X.restrict (c.leg (Sum.inr j)) x
        = X.restrict (E.incl.map (T.edgeHom (Zigzag.Edge.left j)))
            (X.restrict (c.leg (Sum.inl j.castSucc)) x) := restrict_cocone_leg_left X c j x
    have hx' : X.restrict (c.leg (Sum.inr j)) x'
        = X.restrict (E.incl.map (T.edgeHom (Zigzag.Edge.left j)))
            (X.restrict (c.leg (Sum.inl j.castSucc)) x') := restrict_cocone_leg_left X c j x'
    have hface : X.restrict (E.incl.map (T.edgeHom (Zigzag.Edge.left j)))
          (X.restrict (c.leg (Sum.inl j.castSucc)) x)
        = X.restrict (E.incl.map (T.edgeHom (Zigzag.Edge.left j)))
          (X.restrict (c.leg (Sum.inl j.castSucc)) x') :=
      congrArg (X.restrict (E.incl.map (T.edgeHom (Zigzag.Edge.left j)))) (hxx j.castSucc)
    have hright : X.restrict (E.incl.map (T.edgeHom (Zigzag.Edge.left j)))
          (X.restrict (c.leg (Sum.inl j.castSucc)) x)
        = X.restrict (c.leg (Sum.inr j)) x' := Eq.trans hface hx'.symm
    exact Eq.trans hx hright

/-- Closure under amalgamation along the long legs (blueprint lem:amalgamation-closed-long). Let
`E` be a globular extension, `X` a presheaf on `E`, `S` a sub-presheaf of `X` closed under
amalgamation in `X` (def:submodel), `T` a table of width `k`, `c` a colimit cocone under
`ι ∘ Δ_T` with vertex `Z`, and `x ∈ X(Z)` with `c_{L_j}^* x ∈ S` for every `j ≤ k`. Then
`x ∈ S(Z)`.

By def:submodel it suffices that `c_v^* x ∈ S` at every vertex `v` of the zigzag. At a long vertex
this is the hypothesis. At a short vertex `S_j`, `c_{S_j}^* x` is the restriction of `c_{L_j}^* x`
along the face `σ_{T(S_j), T(L_j)}` (`restrict_cocone_leg_left`), which lies in `S` because a
sub-presheaf is closed under restriction (def:sub-presheaf). -/
theorem IsClosedUnderAmalgamation.mem_of_long {E : GlobularExtension} {X : Presheaf E.cat}
    {S : SubPresheaf X} (hS : IsClosedUnderAmalgamation X S) {T : Table}
    {c : Cocone (Functor.comp E.incl T.functor)} (hc : IsColimit c) (x : X.obj c.pt)
    (hx : ∀ j : Fin (T.width + 1), S.mem _ (X.restrict (c.leg (Sum.inl j)) x)) :
    S.mem c.pt x := by
  refine hS T c hc x (fun v => ?_)
  cases v with
  | inl j => exact hx j
  | inr j =>
    have hface : S.mem _ (X.restrict (E.incl.map (T.edgeHom (Zigzag.Edge.left j)))
        (X.restrict (c.leg (Sum.inl j.castSucc)) x)) :=
      S.restrict_mem _ (hx j.castSucc)
    rw [restrict_cocone_leg_left X c j x]
    exact hface

end HomotopyHypothesis.Model
