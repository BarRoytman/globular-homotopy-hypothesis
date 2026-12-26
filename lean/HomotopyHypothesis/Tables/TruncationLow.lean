import HomotopyHypothesis.Tables.TruncationMap

/-!
# Truncating a table of small dimension

This file formalizes `lem:table-truncate-low`, the last result of the blueprint section
`sec:tablecells-truncation`. Let `U` be a table of width `k` and `q` a natural number with
`dim U ≤ q`. Then the kept positions of `U` at `q` are `p_e = e` for every `e ≤ k`
(`Table.keptPos_eq_self`), the source truncation is `U_{≤q} = U` (`Table.truncate_eq_self`), and the
truncation map `ϱ_q : [U_{≤q}] → [U]` is onto in every dimension
(`Table.truncMap_surjective_of_dim_le`). With `Table.truncMap_injective` of
`Tables/TruncationMap.lean`, `ϱ_q` is then bijective. The identity form of `ϱ_q`
(`rem:table-truncate-low-identity`) is not stated, since it would compare cells along the equality
`U_{≤q} = U`.

## Background

In `Tables/Truncation.lean`, `U.keptPos q e` is the kept position `p_e`, `U.truncWidth q` the number
`h` of the `j < k` with `b_j < q`, and `U.truncate q` the source truncation `U_{≤q}`, of width `h`,
with the long labels `min(a_{p_e}, q)` and the short labels `b_{p_e}`. In
`Tables/TruncationMap.lean`, `U.truncMap q` is the truncation map `ϱ_q`, sending the main disk of
`U_{≤q}` at `e` to `[L_{p_e}, σ^=_{a'_e, a_{p_e}}]` with `a'_e = min(a_{p_e}, q)`, and `(U.truncMap q).app m` is its component on
`m`-cells. `U.Cells m` is `[U]_m`; two `m`-cells with equal slots are equal
(`Table.cellSlot_injective`, `thm:table-cells-equal`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

/-- **Truncating a table of small dimension**, part (a) (blueprint `lem:table-truncate-low`). For
a table `U` of width `k` and a natural number `q` with `dim U ≤ q`, `p_e = e` for every `e ≤ k`. -/
theorem Table.keptPos_eq_self (U : Table) {q : Nat} (h : U.dim ≤ q) :
    ∀ {e : Nat}, e < U.width + 1 → U.keptPos q e = e
  -- Induction on `e`: as `b_j < a_j ≤ dim U ≤ q`, each search stops where it starts.
  | 0, _ => firstFrom_eq_of _ (Nat.le_refl 0) (Nat.zero_le _)
      (fun _ h1 h2 => absurd (Nat.lt_of_le_of_lt h1 h2) (Nat.lt_irrefl 0))
      (fun hw => Nat.lt_of_lt_of_le (U.shortAt_lt_longAt hw)
        (Nat.le_trans (U.longAt_le_dim 0) h))
  | e + 1, he => by
    show firstFrom (fun j => U.shortAt j < q) U.width (U.keptPos q e + 1) = e + 1
    rw [U.keptPos_eq_self h (Nat.lt_of_succ_lt he)]
    exact firstFrom_eq_of _ (Nat.le_refl _) (Nat.le_of_lt_succ he)
      (fun _ h1 h2 => absurd (Nat.lt_of_le_of_lt h1 h2) (Nat.lt_irrefl _))
      (fun hw => Nat.lt_of_lt_of_le (U.shortAt_lt_longAt hw)
        (Nat.le_trans (U.longAt_le_dim _) h))

/-- **Truncating a table of small dimension**, part (b) (blueprint `lem:table-truncate-low`). For
a table `U` and a natural number `q` with `dim U ≤ q`, `U_{≤q} = U`. -/
theorem Table.truncate_eq_self (U : Table) {q : Nat} (h : U.dim ≤ q) : U.truncate q = U := by
  -- Here `h = k`, and by part (a) and `min(a_e, q) = a_e` the labels agree (`table_eq`).
  have hall : ∀ j : Nat, j < U.width → U.shortAt j < q := fun j hj =>
    Nat.lt_of_lt_of_le (U.shortAt_lt_longAt hj) (Nat.le_trans (U.longAt_le_dim j) h)
  have hw : U.truncWidth q = U.width := countBelow_of_forall _ U.width hall
  refine table_eq (U.truncate q) U hw (fun i hi hi' => ?_) (fun i hi hi' => ?_)
  · show min (U.longAt (U.keptPos q i)) q = U.label (Sum.inl ⟨i, hi'⟩)
    rw [U.keptPos_eq_self h hi', Nat.min_eq_left (Nat.le_trans (U.longAt_le_dim i) h),
      U.longAt_of_lt hi']
  · show U.shortAt (U.keptPos q i) = U.label (Sum.inr ⟨i, hi'⟩)
    rw [U.keptPos_eq_self h (Nat.lt_succ_of_lt hi'), U.shortAt_of_lt hi']

/-- **Truncating a table of small dimension**, part (c) (blueprint `lem:table-truncate-low`). For
a table `U`, a natural number `q` with `dim U ≤ q`, a natural number `m` and every cell `x` of
`[U]_m`, there is a cell `y` of `[U_{≤q}]_m` with `ϱ_q(y) = x`. With `Table.truncMap_injective`,
`ϱ_q` is then bijective, the form in which `rem:table-truncate-low-identity` is formalized. -/
theorem Table.truncMap_surjective_of_dim_le (U : Table) {q : Nat} (h : U.dim ≤ q) (m : Nat)
    (x : U.Cells m) : ∃ y : (U.truncate q).Cells m, (U.truncMap q).app m y = x := by
  cases Nat.lt_or_ge m q with
  | inl hm => exact U.truncMap_surjective_of_lt q hm x
  | inr hge =>
    -- Case `m ≥ q`: then `m = q`. Write `x = [L_i, y_0]`; then `a_i = q`, `p_i = i` by part (a),
    -- and `x` has the slot of `ϱ_q([L_i, σ^=_{q, a'_i}])`, the main disk of `U_{≤q}` at `i`.
    have hmq : q = m := Nat.le_antisymm hge (Nat.le_trans (U.le_dim_of_cell x) h)
    subst hmq
    refine Exists.elim (U.exists_long x) (fun i hi => Exists.elim hi (fun y0 hy0 => ?_))
    have hqi : q = U.label (Sum.inl i) :=
      Nat.le_antisymm (Globe.le_of_hom y0) (Nat.le_trans (U.label_le_dim i) h)
    have hki : U.keptPos q i.val = i.val := U.keptPos_eq_self h i.isLt
    have hqL : q = U.longAt (U.keptPos q i.val) :=
      Eq.trans hqi (Eq.trans (U.longAt_of_lt i.isLt).symm (congrArg U.longAt hki.symm))
    have hqk : q = U.label (Sum.inl ⟨U.keptPos q i.val, U.keptPos_lt_succ_width q i.val⟩) :=
      Eq.trans hqL (U.longAt_of_lt _)
    have hw : U.truncWidth q = U.width := countBelow_of_forall _ U.width (fun j hj =>
      Nat.lt_of_lt_of_le (U.shortAt_lt_longAt hj) (Nat.le_trans (U.longAt_le_dim j) h))
    have hiF : i.val < (U.truncate q).width + 1 := by
      show i.val < U.truncWidth q + 1
      rw [hw]
      exact i.isLt
    have hle : q ≤ (U.truncate q).label (Sum.inl ⟨i.val, hiF⟩) :=
      Nat.le_min.mpr ⟨Nat.le_of_eq hqL, Nat.le_refl q⟩
    refine ⟨(U.truncate q).cell (Sum.inl ⟨i.val, hiF⟩) (Globe.sourceOrId _ _ hle), ?_⟩
    refine U.cellSlot_injective q ?_
    rw [U.cellSlot_truncMap_cell, hy0, U.cellSlot_long]
    refine Eq.trans (congrArg (fun t => U.longSlot q (U.keptPos q i.val) + t)
      (Globe.sourceBit_of_eq hqk _)) ?_
    rw [hki, Globe.sourceBit_of_eq hqi y0]

end HomotopyHypothesis.Globular
