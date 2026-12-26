import HomotopyHypothesis.Globular.Main
import HomotopyHypothesis.Prerequisites.SubPresheaf

/-!
# Depth

The depth of a cell of a globular set relative to a sub-globular set. Blueprint chapter "Free
models on globular sets" (`ch:free-models`), section "Depth" (`sec:depth`): `def:depth`,
`lem:depth-of-mem` and `lem:depth-face`, with the remarks `rem:depth` and `rem:depth-face`.

For a globular set `W` and a sub-globular set `A ⊆ W`, the depth of a cell `w` is defined from its
boundary alone. A `0`-cell has depth `0`. For an `(n+1)`-cell, look at its source and its target:
a face in `A` contributes `0`, a face `v` outside `A` contributes `depth(v) + 1`, and the depth of
the cell is the larger contribution. So the cells whose source and target lie in `A` have depth
`0`, among them the cells of `A` (`depth_of_mem`). Every face outside `A`, in every lower
dimension, has smaller depth than the cell (`depth_face_lt`, `lem:depth-face`, part (1)). So depth
ranks the cells of `W` outside `A` in the sense of FreeModels/RankedCells.lean: the source and the
target of a cell outside `A` lie in `A` or have smaller depth. Relative to the empty sub-globular
set the depth of an `n`-cell is `n` (`rem:depth`); the library does not state this.

The statements write the face of label `e` of a `b`-cell `w` in dimension `a < b` as the
restriction `W.restrict (Globe.face a b h e) w` along the face of globes (`def:globe-face`), as the
blueprint does; the proofs use its name `gsFace W h e w` (Globular/GlobeFace.lean), equal to it by
definition. The same bounds hold for the members of the element subfunctor `⟨w⟩`
(`SubPresheaf.ofElement w`, `def:element-sub`), which are `w` and its faces: a member outside `A`
of smaller dimension than `w` has smaller depth (`depth_lt_of_mem_ofElement`, part (2)), and every
member has depth at most that of `w` (`depth_le_of_mem_ofElement`, part (3)).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable (W : Presheaf Globe.category) (A : SubPresheaf W)

open Classical in
/-- The contribution of an `n`-cell `v` to the depth (`def:depth`): `0` if `v` lies in `A`, and
`d(v) + 1` otherwise, where `d` is the depth in dimension `n`. -/
noncomputable def depthContribution {n : Nat} (d : W.obj n → Nat) (v : W.obj n) : Nat :=
  if A.mem n v then 0 else d v + 1

/-- The depth of a cell of `W` relative to `A` (`def:depth`), by recursion on the dimension: `0` in
dimension `0`; in dimension `n + 1`, the larger of the contributions of the restrictions of the
cell along the faces `σ_{n,n+1}` and `τ_{n,n+1}` (`def:globe-face`). The recursion is written with
`Nat.rec`, so that `depth W A (n + 1) w` is the maximum of the two contributions by definition. -/
noncomputable def depth : (n : Nat) → W.obj n → Nat :=
  Nat.rec (motive := fun n => W.obj n → Nat) (fun _ => 0)
    (fun n d w =>
      Nat.max
        (depthContribution W A d
          (W.restrict (Globe.face n (n + 1) (Nat.lt_succ_self n) Globe.Face.sigma) w))
        (depthContribution W A d
          (W.restrict (Globe.face n (n + 1) (Nat.lt_succ_self n) Globe.Face.tau) w)))

/-- Cells of the sub-globular set have depth zero (`lem:depth-of-mem`). For every `n` and every
`v ∈ A(D_n)`, the depth of `v` is `0`: its two faces lie in `A`, since `A` is closed under
restriction, so both contributions are `0`. -/
theorem depth_of_mem : ∀ (n : Nat) (v : W.obj n), A.mem n v → depth W A n v = 0
  | 0, _, _ => rfl
  | n + 1, v, hv => by
    have hσ : depthContribution W A (depth W A n)
        (gsFace W (Nat.lt_succ_self n) Globe.Face.sigma v) = 0 :=
      ite_eq_left (A.restrict_mem _ hv)
    have hτ : depthContribution W A (depth W A n)
        (gsFace W (Nat.lt_succ_self n) Globe.Face.tau v) = 0 :=
      ite_eq_left (A.restrict_mem _ hv)
    show Nat.max
        (depthContribution W A (depth W A n) (gsFace W (Nat.lt_succ_self n) Globe.Face.sigma v))
        (depthContribution W A (depth W A n) (gsFace W (Nat.lt_succ_self n) Globe.Face.tau v))
      = 0
    rw [hσ, hτ]
    rfl

/-- The case `a = n`, `b = n + 1` of `lem:depth-face`, part (1), a step of its proof with no
blueprint node of its own. For `w ∈ W_{n+1}` and a label `e` with `e_{n,n+1}^* w` outside `A`, the
face contributes its depth plus one, and the depth of `w` is the larger of the two contributions,
so it exceeds the depth of the face. -/
theorem depth_face_lt_succ (n : Nat) (e : Globe.Face) (w : W.obj (n + 1))
    (hv : ¬ A.mem n (gsFace W (Nat.lt_succ_self n) e w)) :
    depth W A n (gsFace W (Nat.lt_succ_self n) e w) < depth W A (n + 1) w := by
  have hc : depthContribution W A (depth W A n) (gsFace W (Nat.lt_succ_self n) e w)
      = depth W A n (gsFace W (Nat.lt_succ_self n) e w) + 1 :=
    ite_eq_right hv
  have hle : depthContribution W A (depth W A n) (gsFace W (Nat.lt_succ_self n) e w)
      ≤ depth W A (n + 1) w := by
    cases e with
    | sigma => exact Nat.le_max_left _ _
    | tau => exact Nat.le_max_right _ _
  rw [hc] at hle
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hle

/-- Faces outside the sub-globular set have smaller depth (`lem:depth-face`, part (1)). For `a < b`,
a label `e` and `w ∈ W_b`, if the face `e_{a,b}^* w` is not in `A`, its depth is less than that of
`w`. By induction on `b`. For `a = b - 1` this is `depth_face_lt_succ`. For `a < b - 1`,
`e_{a,b}^* w = e_{a,b-1}^*(σ_{b-1,b}^* w)` (`lem:globe-comp-face`: the label of the lower face
survives; `gsFace_gsFace`); the face `σ_{b-1,b}^* w` is outside `A`, since `A` is closed under
restriction, so `depth(e_{a,b}^* w) < depth(σ_{b-1,b}^* w) < depth(w)`. -/
theorem depth_face_lt {a b : Nat} (h : a < b) (e : Globe.Face) (w : W.obj b)
    (hv : ¬ A.mem a (W.restrict (Globe.face a b h e) w)) :
    depth W A a (W.restrict (Globe.face a b h e) w) < depth W A b w := by
  show depth W A a (gsFace W h e w) < depth W A b w
  induction b generalizing a with
  | zero => exact absurd h (Nat.not_lt_zero a)
  | succ n ih =>
    cases Nat.lt_or_ge a n with
    | inl han =>
      have hres : gsFace W han e (gsFace W (Nat.lt_succ_self n) Globe.Face.sigma w)
          = gsFace W h e w :=
        gsFace_gsFace W han (Nat.lt_succ_self n) e Globe.Face.sigma w
      have hv' : ¬ A.mem a (gsFace W han e (gsFace W (Nat.lt_succ_self n) Globe.Face.sigma w)) :=
        fun hm => hv (Eq.subst (motive := fun t => A.mem a t) hres hm)
      have hσ : ¬ A.mem n (gsFace W (Nat.lt_succ_self n) Globe.Face.sigma w) :=
        fun hm => hv' (A.restrict_mem (Globe.face a n han e) hm)
      have h1 : depth W A a (gsFace W han e (gsFace W (Nat.lt_succ_self n) Globe.Face.sigma w))
          < depth W A n (gsFace W (Nat.lt_succ_self n) Globe.Face.sigma w) :=
        ih han _ hv'
      have h2 : depth W A n (gsFace W (Nat.lt_succ_self n) Globe.Face.sigma w)
          < depth W A (n + 1) w :=
        depth_face_lt_succ W A n Globe.Face.sigma w hσ
      rw [← hres]
      exact Nat.lt_trans h1 h2
    | inr hna =>
      have ha : a = n := Nat.le_antisymm (Nat.le_of_lt_succ h) hna
      subst ha
      exact depth_face_lt_succ W A a e w hv

/-- Members of the element subfunctor of smaller dimension (`lem:depth-face`, part (2)). For
`k < n`, `w ∈ W_n` and a member `v ∈ ⟨w⟩(D_k)` of the element subfunctor of `w` (`def:element-sub`)
that is not in `A`, the depth of `v` is less than that of `w`: `v` is the restriction of `w` along a
morphism of globes `D_k → D_n`, which is a face since `k < n` (`Globe.hom_eq_face_of_lt`), and
part (1) applies. Neither hypothesis can be dropped: for `k = n` the member is `w` itself, and a
member in `A` has depth `0` (`rem:depth-face`). -/
theorem depth_lt_of_mem_ofElement {k n : Nat} (hk : k < n) (w : W.obj n) {v : W.obj k}
    (hv : (SubPresheaf.ofElement w).mem k v) (hA : ¬ A.mem k v) :
    depth W A k v < depth W A n w := by
  refine Exists.elim hv (fun g hg => ?_)
  subst hg
  refine Exists.elim (Globe.hom_eq_face_of_lt g hk) (fun e he => ?_)
  subst he
  exact depth_face_lt W A hk e w hA

/-- Members of the element subfunctor (`lem:depth-face`, part (3)). For `w ∈ W_n`, every member
`v ∈ ⟨w⟩(D_k)` of the element subfunctor of `w` (`w` and its faces) has depth at most that of `w`.
A member in `A` has depth `0` (`depth_of_mem`); a member outside `A` of smaller dimension has
smaller depth (`depth_lt_of_mem_ofElement`); and a member of the dimension of `w` is `w`, since the
only morphism of globes `D_n → D_n` is the identity (`lem:globe-hom`). No hypothesis `k ≤ n` is
needed: it follows from membership, as there is no morphism of globes `D_k → D_n` for `n < k`
(`lem:globe-hom-descend`). -/
theorem depth_le_of_mem_ofElement {k n : Nat} (w : W.obj n) {v : W.obj k}
    (hv : (SubPresheaf.ofElement w).mem k v) : depth W A k v ≤ depth W A n w := by
  by_cases hA : A.mem k v
  · rw [depth_of_mem W A k v hA]
    exact Nat.zero_le _
  · cases Nat.lt_or_ge k n with
    | inl hlt => exact Nat.le_of_lt (depth_lt_of_mem_ofElement W A hlt w hv hA)
    | inr hge =>
      refine Exists.elim hv (fun g hg => ?_)
      cases Nat.lt_or_ge n k with
      | inl hnk => exact False.elim (Globe.hom_elim_of_lt hnk g)
      | inr hle =>
        have hkn : k = n := Nat.le_antisymm hle hge
        subst hkn
        subst hg
        have hg' : g = Globe.id k := Globe.eq_id k g
        subst hg'
        exact Eq.subst (motive := fun t => depth W A k t ≤ depth W A k w)
          (W.restrict_id k w).symm (Nat.le_refl _)

end HomotopyHypothesis.Model
