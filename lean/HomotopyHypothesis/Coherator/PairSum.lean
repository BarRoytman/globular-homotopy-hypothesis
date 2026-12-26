import HomotopyHypothesis.Globular.Main

/-!
# Binary globular sums

This file formalizes the blueprint section "Binary globular sums" (`sec:pair-sums`,
chapter/coherators/pairsums.tex) of the chapter "Coherators": the table of two globes glued along
a common face (`def:pair-table`, `lem:point-pair-table-dim`), its chosen globular sum in a
globular extension and the two legs (`def:pair-sum`, `lem:pair-sum-glue`, `def:pair-sum-desc`,
`lem:pair-sum-desc`), and the maps between such sums that replace one globe by a face of the next
one (`def:pair-sum-extend`, `lem:pair-sum-extend-legs-one`, `lem:pair-sum-extend-legs-zero`,
`lem:pair-sum-extend`).

`Table.pair p j q` is the table of width one with long labels `p`, `q` and short label `j`
(`j < p`, `j < q`): its diagram is `D_p ← D_j → D_q`, the left edge the source face and the
right edge the target face. So a cocone is a pair of legs `ℓ₀ : D_p → Z`, `ℓ₁ : D_q → Z` with
`ℓ₀ ∘ σ_{j,p} = ℓ₁ ∘ τ_{j,q}`: the `j`-source of the cell at position 0 is the `j`-target of the
cell at position 1 (the table convention, position 0 applied last). The composite `x ∗_j y` of a
`p`-cell `x` after a `q`-cell `y` lives on this sum.

A face from dimension `a` to dimension `b` is `Globe.face a b h e`, for every proof `h : a < b`.
Faces are never indexed by a difference of dimensions, so no cell is cast along an equation
between dimensions.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

/-- **Binary tables** (blueprint `def:pair-table`). The table `T^{p,q}_j` of width one with
long labels `p` (position 0) and `q` (position 1) and short label `j`, for `j < p` and `j < q`. -/
def Table.pair (p j q : Nat) (hp : j < p) (hq : j < q) : Table where
  width := 1
  label
    | Sum.inl ⟨0, _⟩ => p
    | Sum.inl ⟨_ + 1, _⟩ => q
    | Sum.inr _ => j
  edge_lt e := by
    cases e with
    | left i =>
      match i with
      | ⟨0, _⟩ => exact hp
    | right i =>
      match i with
      | ⟨0, _⟩ => exact hq

/-- The long vertex at position 0 of the binary table (blueprint `def:pair-table`). -/
abbrev Table.pairV0 : Zigzag.Vert 1 := Sum.inl ⟨0, Nat.zero_lt_succ 1⟩

/-- The long vertex at position 1 of the binary table (blueprint `def:pair-table`). -/
abbrev Table.pairV1 : Zigzag.Vert 1 := Sum.inl ⟨1, Nat.lt_succ_self 1⟩

/-- **Dimension of a binary table** (blueprint `lem:point-pair-table-dim`). Let `p`, `j`, `q` and `m` be
natural numbers with `j < p`, `j < q`, `p ≤ m` and `q ≤ m`. Then the binary table `T^{p,q}_j`
satisfies `dim T^{p,q}_j ≤ m`. -/
theorem Table.dim_pair_le (p j q : Nat) (hp : j < p) (hq : j < q) {m : Nat} (hpm : p ≤ m)
    (hqm : q ≤ m) : (Table.pair p j q hp hq).dim ≤ m := by
  -- The long labels of `T^{p,q}_j` are `p` at position `0` and `q` at position `1`; there is no
  -- position beyond `1`.
  refine Table.dim_le_of (Table.pair p j q hp hq) (fun i => ?_)
  cases i with
  | mk v hv =>
    cases v with
    | zero => exact hpm
    | succ v =>
      cases v with
      | zero => exact hqm
      | succ v => exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hv)) (Nat.not_lt_zero v)

variable (E : GlobularExtension)

/-- **Binary globular sums** (blueprint `def:pair-sum`). The chosen globular sum
`D_p ∗_j D_q` of the binary table in `E`: the vertex of the chosen colimit cocone. -/
noncomputable def pairSum (p j q : Nat) (hp : j < p) (hq : j < q) : E.cat.Obj :=
  (chosenCocone E (Table.pair p j q hp hq)).pt

/-- The leg `ℓ₀` at position 0 of a binary globular sum, a `p`-cell at the sum (blueprint
`def:pair-sum`). -/
noncomputable def pairLeg0 (p j q : Nat) (hp : j < p) (hq : j < q) :
    E.Cell p (pairSum E p j q hp hq) :=
  (chosenCocone E (Table.pair p j q hp hq)).leg Table.pairV0

/-- The leg `ℓ₁` at position 1 of a binary globular sum, a `q`-cell at the sum (blueprint
`def:pair-sum`). -/
noncomputable def pairLeg1 (p j q : Nat) (hp : j < p) (hq : j < q) :
    E.Cell q (pairSum E p j q hp hq) :=
  (chosenCocone E (Table.pair p j q hp hq)).leg Table.pairV1

/-- **The gluing equation of a binary sum** (blueprint `lem:pair-sum-glue`). The two legs
satisfy `ℓ₀ ∘ σ_{j,p} = ℓ₁ ∘ τ_{j,q}`. -/
theorem pairLeg_glue (p j q : Nat) (hp : j < p) (hq : j < q) :
    E.cat.comp (pairLeg0 E p j q hp hq) (E.incl.map (Globe.face j p hp Globe.Face.sigma))
      = E.cat.comp (pairLeg1 E p j q hp hq) (E.incl.map (Globe.face j q hq Globe.Face.tau)) :=
  cocone_glue E.incl (Table.pair p j q hp hq) (chosenCocone E (Table.pair p j q hp hq))
    ⟨0, Nat.zero_lt_one⟩

/-- **The universal property of a binary sum**, uniqueness (blueprint `lem:pair-sum-desc`).
Two morphisms out of the binary sum that agree after both legs are equal, the legs forming a
colimit cocone. -/
theorem pairSum_hom_ext (p j q : Nat) (hp : j < p) (hq : j < q) {Z : E.cat.Obj}
    (f g : E.cat.Hom (pairSum E p j q hp hq) Z)
    (h0 : E.cat.comp f (pairLeg0 E p j q hp hq) = E.cat.comp g (pairLeg0 E p j q hp hq))
    (h1 : E.cat.comp f (pairLeg1 E p j q hp hq) = E.cat.comp g (pairLeg1 E p j q hp hq)) :
    f = g := by
  refine cocone_hom_ext_long E.incl (Table.pair p j q hp hq)
    (chosenCocone_isColimit E (Table.pair p j q hp hq)) f g ?_
  intro i
  match i with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨k + 2, hk⟩ =>
    exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hk)) (Nat.not_lt_zero k)

/-- The legs `u : D_p → Z` at position 0 and `v : D_q → Z` at position 1, as a family on the
long row of the binary table: the long legs of the cocone `d` of `def:pair-sum-desc`, which
`coconeOfLong` (`def:cocone-of-long`) completes. -/
def pairLongLeg (p j q : Nat) (hp : j < p) (hq : j < q) {Z : E.cat.Obj}
    (u : E.cat.Hom (E.incl.obj p) Z) (v : E.cat.Hom (E.incl.obj q) Z) :
    (i : Fin ((Table.pair p j q hp hq).width + 1)) →
      E.cat.Hom (E.incl.obj ((Table.pair p j q hp hq).label (Sum.inl i))) Z
  | ⟨0, _⟩ => u
  | ⟨_ + 1, _⟩ => v

/-- **Morphisms out of a binary sum** (blueprint `def:pair-sum-desc`). For `u : D_p → Z` and
`v : D_q → Z` with `u ∘ σ_{j,p} = v ∘ τ_{j,q}`, the morphism `⟨u, v⟩` with `⟨u, v⟩ ∘ ℓ₀ = u` and
`⟨u, v⟩ ∘ ℓ₁ = v` (`pairDesc_leg0`, `pairDesc_leg1`); it is the only one, by
`pairSum_hom_ext`. -/
noncomputable def pairDesc (p j q : Nat) (hp : j < p) (hq : j < q) {Z : E.cat.Obj}
    (u : E.cat.Hom (E.incl.obj p) Z) (v : E.cat.Hom (E.incl.obj q) Z)
    (h : E.cat.comp u (E.incl.map (Globe.face j p hp Globe.Face.sigma))
      = E.cat.comp v (E.incl.map (Globe.face j q hq Globe.Face.tau))) :
    E.cat.Hom (pairSum E p j q hp hq) Z :=
  (chosenCocone_isColimit E (Table.pair p j q hp hq)).desc
    (coconeOfLong E.incl (Table.pair p j q hp hq) Z (pairLongLeg E p j q hp hq u v)
      (fun i => match i with
        | ⟨0, _⟩ => h))

/-- **The universal property of a binary sum**, first leg (blueprint `lem:pair-sum-desc`):
`⟨u, v⟩ ∘ ℓ₀ = u`. -/
theorem pairDesc_leg0 (p j q : Nat) (hp : j < p) (hq : j < q) {Z : E.cat.Obj}
    (u : E.cat.Hom (E.incl.obj p) Z) (v : E.cat.Hom (E.incl.obj q) Z)
    (h : E.cat.comp u (E.incl.map (Globe.face j p hp Globe.Face.sigma))
      = E.cat.comp v (E.incl.map (Globe.face j q hq Globe.Face.tau))) :
    E.cat.comp (pairDesc E p j q hp hq u v h) (pairLeg0 E p j q hp hq) = u :=
  (chosenCocone_isColimit E (Table.pair p j q hp hq)).desc_leg _ Table.pairV0

/-- **The universal property of a binary sum**, second leg (blueprint `lem:pair-sum-desc`):
`⟨u, v⟩ ∘ ℓ₁ = v`. -/
theorem pairDesc_leg1 (p j q : Nat) (hp : j < p) (hq : j < q) {Z : E.cat.Obj}
    (u : E.cat.Hom (E.incl.obj p) Z) (v : E.cat.Hom (E.incl.obj q) Z)
    (h : E.cat.comp u (E.incl.map (Globe.face j p hp Globe.Face.sigma))
      = E.cat.comp v (E.incl.map (Globe.face j q hq Globe.Face.tau))) :
    E.cat.comp (pairDesc E p j q hp hq u v h) (pairLeg1 E p j q hp hq) = v :=
  (chosenCocone_isColimit E (Table.pair p j q hp hq)).desc_leg _ Table.pairV1

/-- The gluing equation of the legs of `pairExt1`: in `D_p ∗_j D_{q+1}`,
`ℓ₀ ∘ σ_{j,p} = (ℓ₁ ∘ ε_{q,q+1}) ∘ τ_{j,q}`, from the gluing equation there and
`ε_{q,q+1} ∘ τ_{j,q} = τ_{j,q+1}`. No blueprint node of its own: it is the well-definedness of
`def:pair-sum-extend` at position 1. -/
theorem pairExt1_glue (p j q : Nat) (hp : j < p) (hq : j < q) (e : Globe.Face) :
    E.cat.comp (pairLeg0 E p j (q + 1) hp (Nat.lt_succ_of_lt hq))
        (E.incl.map (Globe.face j p hp Globe.Face.sigma))
      = E.cat.comp (E.cat.comp (pairLeg1 E p j (q + 1) hp (Nat.lt_succ_of_lt hq))
          (E.incl.map (Globe.face q (q + 1) (Nat.lt_succ_self q) e)))
          (E.incl.map (Globe.face j q hq Globe.Face.tau)) := by
  refine Eq.trans (pairLeg_glue E p j (q + 1) hp (Nat.lt_succ_of_lt hq)) ?_
  refine Eq.trans ?_ (E.cat.assoc _ _ _).symm
  exact congrArg (fun t => E.cat.comp (pairLeg1 E p j (q + 1) hp (Nat.lt_succ_of_lt hq)) t)
    (E.map_comp_face j q (q + 1) _ hq (Nat.lt_succ_of_lt hq) Globe.Face.tau).symm

/-- **Extensions of a binary sum**, at position 1 (blueprint `def:pair-sum-extend`). For a
label `ε`, the morphism `ext₁(ε) = ⟨ℓ₀, ℓ₁ ∘ ε_{q,q+1}⟩ : D_p ∗_j D_q → D_p ∗_j D_{q+1}`, which
replaces the globe at position 1 by a face of the next globe. -/
noncomputable def pairExt1 (p j q : Nat) (hp : j < p) (hq : j < q) (e : Globe.Face) :
    E.cat.Hom (pairSum E p j q hp hq) (pairSum E p j (q + 1) hp (Nat.lt_succ_of_lt hq)) :=
  pairDesc E p j q hp hq (pairLeg0 E p j (q + 1) hp (Nat.lt_succ_of_lt hq))
    (E.cat.comp (pairLeg1 E p j (q + 1) hp (Nat.lt_succ_of_lt hq))
      (E.incl.map (Globe.face q (q + 1) (Nat.lt_succ_self q) e)))
    (pairExt1_glue E p j q hp hq e)

/-- **The legs of the extensions at position 1**, first leg (blueprint
`lem:pair-sum-extend-legs-one`): `ext₁(ε) ∘ ℓ₀ = ℓ₀`. -/
theorem pairExt1_leg0 (p j q : Nat) (hp : j < p) (hq : j < q) (e : Globe.Face) :
    E.cat.comp (pairExt1 E p j q hp hq e) (pairLeg0 E p j q hp hq)
      = pairLeg0 E p j (q + 1) hp (Nat.lt_succ_of_lt hq) :=
  pairDesc_leg0 E p j q hp hq _ _ (pairExt1_glue E p j q hp hq e)

/-- **The legs of the extensions at position 1**, second leg (blueprint
`lem:pair-sum-extend-legs-one`): `ext₁(ε) ∘ ℓ₁ = ℓ₁ ∘ ε_{q,q+1}`. -/
theorem pairExt1_leg1 (p j q : Nat) (hp : j < p) (hq : j < q) (e : Globe.Face) :
    E.cat.comp (pairExt1 E p j q hp hq e) (pairLeg1 E p j q hp hq)
      = E.cat.comp (pairLeg1 E p j (q + 1) hp (Nat.lt_succ_of_lt hq))
          (E.incl.map (Globe.face q (q + 1) (Nat.lt_succ_self q) e)) :=
  pairDesc_leg1 E p j q hp hq _ _ (pairExt1_glue E p j q hp hq e)

/-- The gluing equation of the legs of `pairExt0`: in `D_{p+1} ∗_j D_q`,
`(ℓ₀ ∘ ε_{p,p+1}) ∘ σ_{j,p} = ℓ₁ ∘ τ_{j,q}`, from `ε_{p,p+1} ∘ σ_{j,p} = σ_{j,p+1}` and the gluing
equation there. No blueprint node of its own: it is the well-definedness of
`def:pair-sum-extend` at position 0. -/
theorem pairExt0_glue (p j q : Nat) (hp : j < p) (hq : j < q) (e : Globe.Face) :
    E.cat.comp (E.cat.comp (pairLeg0 E (p + 1) j q (Nat.lt_succ_of_lt hp) hq)
          (E.incl.map (Globe.face p (p + 1) (Nat.lt_succ_self p) e)))
        (E.incl.map (Globe.face j p hp Globe.Face.sigma))
      = E.cat.comp (pairLeg1 E (p + 1) j q (Nat.lt_succ_of_lt hp) hq)
          (E.incl.map (Globe.face j q hq Globe.Face.tau)) := by
  refine Eq.trans (E.cat.assoc _ _ _) ?_
  refine Eq.trans (congrArg
    (fun t => E.cat.comp (pairLeg0 E (p + 1) j q (Nat.lt_succ_of_lt hp) hq) t)
    (E.map_comp_face j p (p + 1) _ hp (Nat.lt_succ_of_lt hp) Globe.Face.sigma)) ?_
  exact pairLeg_glue E (p + 1) j q (Nat.lt_succ_of_lt hp) hq

/-- **Extensions of a binary sum**, at position 0 (blueprint `def:pair-sum-extend`). For a
label `ε`, the morphism `ext₀(ε) = ⟨ℓ₀ ∘ ε_{p,p+1}, ℓ₁⟩ : D_p ∗_j D_q → D_{p+1} ∗_j D_q`, which
replaces the globe at position 0 by a face of the next globe. -/
noncomputable def pairExt0 (p j q : Nat) (hp : j < p) (hq : j < q) (e : Globe.Face) :
    E.cat.Hom (pairSum E p j q hp hq) (pairSum E (p + 1) j q (Nat.lt_succ_of_lt hp) hq) :=
  pairDesc E p j q hp hq
    (E.cat.comp (pairLeg0 E (p + 1) j q (Nat.lt_succ_of_lt hp) hq)
      (E.incl.map (Globe.face p (p + 1) (Nat.lt_succ_self p) e)))
    (pairLeg1 E (p + 1) j q (Nat.lt_succ_of_lt hp) hq)
    (pairExt0_glue E p j q hp hq e)

/-- **The legs of the extensions at position 0**, first leg (blueprint
`lem:pair-sum-extend-legs-zero`): `ext₀(ε) ∘ ℓ₀ = ℓ₀ ∘ ε_{p,p+1}`. -/
theorem pairExt0_leg0 (p j q : Nat) (hp : j < p) (hq : j < q) (e : Globe.Face) :
    E.cat.comp (pairExt0 E p j q hp hq e) (pairLeg0 E p j q hp hq)
      = E.cat.comp (pairLeg0 E (p + 1) j q (Nat.lt_succ_of_lt hp) hq)
          (E.incl.map (Globe.face p (p + 1) (Nat.lt_succ_self p) e)) :=
  pairDesc_leg0 E p j q hp hq _ _ (pairExt0_glue E p j q hp hq e)

/-- **The legs of the extensions at position 0**, second leg (blueprint
`lem:pair-sum-extend-legs-zero`): `ext₀(ε) ∘ ℓ₁ = ℓ₁`. -/
theorem pairExt0_leg1 (p j q : Nat) (hp : j < p) (hq : j < q) (e : Globe.Face) :
    E.cat.comp (pairExt0 E p j q hp hq e) (pairLeg1 E p j q hp hq)
      = pairLeg1 E (p + 1) j q (Nat.lt_succ_of_lt hp) hq :=
  pairDesc_leg1 E p j q hp hq _ _ (pairExt0_glue E p j q hp hq e)

/-- **Two consecutive extensions**, at position 1 (blueprint `lem:pair-sum-extend` (1)). Two
consecutive extensions at position 1 do not depend on the label of the outer one:
`ext₁(ε) ∘ ext₁(ε') = ext₁(ε'') ∘ ext₁(ε')` as morphisms `D_p ∗_j D_q → D_p ∗_j D_{q+2}`, because
`ε_{q+1,q+2} ∘ ε'_{q,q+1} = ε'_{q,q+2}` for every label `ε`. -/
theorem pairExt1_comp (p j q : Nat) (hp : j < p) (hq : j < q) (e e' e'' : Globe.Face) :
    E.cat.comp (pairExt1 E p j (q + 1) hp (Nat.lt_succ_of_lt hq) e) (pairExt1 E p j q hp hq e')
      = E.cat.comp (pairExt1 E p j (q + 1) hp (Nat.lt_succ_of_lt hq) e'')
          (pairExt1 E p j q hp hq e') := by
  -- Both sides are `⟨ℓ₀, ℓ₁ ∘ ε'_{q,q+2}⟩`; the two legs are computed for any outer label.
  have h0 : ∀ e₀ : Globe.Face,
      E.cat.comp (E.cat.comp (pairExt1 E p j (q + 1) hp (Nat.lt_succ_of_lt hq) e₀)
          (pairExt1 E p j q hp hq e')) (pairLeg0 E p j q hp hq)
        = pairLeg0 E p j (q + 1 + 1) hp (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hq)) := by
    intro e₀
    refine Eq.trans (E.cat.assoc _ _ _) ?_
    refine Eq.trans (congrArg
      (fun t => E.cat.comp (pairExt1 E p j (q + 1) hp (Nat.lt_succ_of_lt hq) e₀) t)
      (pairExt1_leg0 E p j q hp hq e')) ?_
    exact pairExt1_leg0 E p j (q + 1) hp (Nat.lt_succ_of_lt hq) e₀
  have h1 : ∀ e₀ : Globe.Face,
      E.cat.comp (E.cat.comp (pairExt1 E p j (q + 1) hp (Nat.lt_succ_of_lt hq) e₀)
          (pairExt1 E p j q hp hq e')) (pairLeg1 E p j q hp hq)
        = E.cat.comp (pairLeg1 E p j (q + 1 + 1) hp (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hq)))
          (E.incl.map (Globe.face q (q + 1 + 1) (Nat.lt_succ_of_lt (Nat.lt_succ_self q)) e')) := by
    intro e₀
    refine Eq.trans (E.cat.assoc _ _ _) ?_
    refine Eq.trans (congrArg
      (fun t => E.cat.comp (pairExt1 E p j (q + 1) hp (Nat.lt_succ_of_lt hq) e₀) t)
      (pairExt1_leg1 E p j q hp hq e')) ?_
    refine Eq.trans (E.cat.assoc _ _ _).symm ?_
    refine Eq.trans (congrArg (fun t => E.cat.comp t
        (E.incl.map (Globe.face q (q + 1) (Nat.lt_succ_self q) e')))
      (pairExt1_leg1 E p j (q + 1) hp (Nat.lt_succ_of_lt hq) e₀)) ?_
    refine Eq.trans (E.cat.assoc _ _ _) ?_
    exact congrArg (fun t => E.cat.comp
        (pairLeg1 E p j (q + 1 + 1) hp (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hq))) t)
      (E.map_comp_face q (q + 1) (q + 1 + 1) _ (Nat.lt_succ_self q)
        (Nat.lt_succ_of_lt (Nat.lt_succ_self q)) e')
  exact pairSum_hom_ext E p j q hp hq _ _ (Eq.trans (h0 e) (h0 e'').symm)
    (Eq.trans (h1 e) (h1 e'').symm)

/-- **Two consecutive extensions**, at position 0 (blueprint `lem:pair-sum-extend` (2)):
`ext₀(ε) ∘ ext₀(ε') = ext₀(ε'') ∘ ext₀(ε')` as morphisms `D_p ∗_j D_q → D_{p+2} ∗_j D_q`. -/
theorem pairExt0_comp (p j q : Nat) (hp : j < p) (hq : j < q) (e e' e'' : Globe.Face) :
    E.cat.comp (pairExt0 E (p + 1) j q (Nat.lt_succ_of_lt hp) hq e) (pairExt0 E p j q hp hq e')
      = E.cat.comp (pairExt0 E (p + 1) j q (Nat.lt_succ_of_lt hp) hq e'')
          (pairExt0 E p j q hp hq e') := by
  -- Both sides are `⟨ℓ₀ ∘ ε'_{p,p+2}, ℓ₁⟩`; the two legs are computed for any outer label.
  have h0 : ∀ e₀ : Globe.Face,
      E.cat.comp (E.cat.comp (pairExt0 E (p + 1) j q (Nat.lt_succ_of_lt hp) hq e₀)
          (pairExt0 E p j q hp hq e')) (pairLeg0 E p j q hp hq)
        = E.cat.comp (pairLeg0 E (p + 1 + 1) j q (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hp)) hq)
          (E.incl.map (Globe.face p (p + 1 + 1) (Nat.lt_succ_of_lt (Nat.lt_succ_self p)) e')) := by
    intro e₀
    refine Eq.trans (E.cat.assoc _ _ _) ?_
    refine Eq.trans (congrArg
      (fun t => E.cat.comp (pairExt0 E (p + 1) j q (Nat.lt_succ_of_lt hp) hq e₀) t)
      (pairExt0_leg0 E p j q hp hq e')) ?_
    refine Eq.trans (E.cat.assoc _ _ _).symm ?_
    refine Eq.trans (congrArg (fun t => E.cat.comp t
        (E.incl.map (Globe.face p (p + 1) (Nat.lt_succ_self p) e')))
      (pairExt0_leg0 E (p + 1) j q (Nat.lt_succ_of_lt hp) hq e₀)) ?_
    refine Eq.trans (E.cat.assoc _ _ _) ?_
    exact congrArg (fun t => E.cat.comp
        (pairLeg0 E (p + 1 + 1) j q (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hp)) hq) t)
      (E.map_comp_face p (p + 1) (p + 1 + 1) _ (Nat.lt_succ_self p)
        (Nat.lt_succ_of_lt (Nat.lt_succ_self p)) e')
  have h1 : ∀ e₀ : Globe.Face,
      E.cat.comp (E.cat.comp (pairExt0 E (p + 1) j q (Nat.lt_succ_of_lt hp) hq e₀)
          (pairExt0 E p j q hp hq e')) (pairLeg1 E p j q hp hq)
        = pairLeg1 E (p + 1 + 1) j q (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hp)) hq := by
    intro e₀
    refine Eq.trans (E.cat.assoc _ _ _) ?_
    refine Eq.trans (congrArg
      (fun t => E.cat.comp (pairExt0 E (p + 1) j q (Nat.lt_succ_of_lt hp) hq e₀) t)
      (pairExt0_leg1 E p j q hp hq e')) ?_
    exact pairExt0_leg1 E (p + 1) j q (Nat.lt_succ_of_lt hp) hq e₀
  exact pairSum_hom_ext E p j q hp hq _ _ (Eq.trans (h0 e) (h0 e'').symm)
    (Eq.trans (h1 e) (h1 e'').symm)

end HomotopyHypothesis.Globular
