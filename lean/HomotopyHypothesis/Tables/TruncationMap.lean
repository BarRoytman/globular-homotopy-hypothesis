import HomotopyHypothesis.Tables.Truncation
import HomotopyHypothesis.Globular.TableFamilies
import HomotopyHypothesis.Globular.TableSlotsEqual

/-!
# The truncation map of a source truncation

Let `U` be a table of width `k` with long labels `a_i` and short labels `b_j`, let `q` be a natural
number, let `h` be the number of `j < k` with `b_j < q`, let `p_0 < ⋯ < p_h` be the kept positions
of `U` at `q`, and let `a'_e = min(a_{p_e}, q)` be the long label of the source truncation `U_{≤q}`
at `e ≤ h`. This file formalizes the second half of the blueprint section
`sec:tablecells-truncation`. It defines the truncation family `x_e = [L_{p_e}, σ^=_{a'_e, a_{p_e}}]`
(`e ≤ h`), a family over `U_{≤q}` in `[U]`, and the truncation map `ϱ_q = ⌈x⌉ : [U_{≤q}] → [U]`
(`def:table-trunc-family`). The main results are `Table.truncMap_injective` and
`Table.truncMap_surjective_of_lt` (`thm:table-trunc-map`): `ϱ_q` is injective in every dimension
and onto in every dimension `m < q`. That `U_{≤q} = U` and `ϱ_q` is onto in every dimension when
`dim U ≤ q` (`lem:table-truncate-low`) is in `Tables/TruncationLow.lean`. Every proof decides an equality of cells by comparing slots
(`thm:table-cells-equal`), with the slot computations of `lem:table-trunc-slots`.

The proofs follow the blueprint, with one difference. Where the blueprint takes the main disk
`[L_e, id_m]` of `U_{≤q}` at a position `e` with `a'_e = m`, the formalization takes the equal cell
`[L_e, σ^=_{m, a'_e}]`, which needs no transport along the equality `a'_e = m`.

## Background

In `Tables/Truncation.lean`, `U.truncWidth q` is `h`, `U.keptPos q e` is `p_e` (defined for every
natural number `e`, and equal to `k` for `e ≥ h`), and `U.truncate q` is `U_{≤q}`, of width `h`,
with the long labels `a'_e` and the short labels `b_{p_e}`. The labels `U.longAt i` and
`U.shortAt j` (`Globular/TableLabels.lean`) are `a_i` and `b_j` read at every natural number. For
`m ≤ a`, `Globe.sourceOrId m a _` (`Globular/GlobeCases.lean`) is `σ^=_{m,a} : D_m → D_a`, the
source face `σ_{m,a}` if `m < a` and `id_a` if `m = a`; `Globe.comp g f` is `g ∘ f`. A family
over a table `T` in a globular set `W` (`Table.IsFamily`, `Globular/TableFamilies.lean`) is a tuple of
cells `x_i ∈ W_{a_i}` (`i ≤ k`) with `σ_{b_j,a_j}^* x_j = τ_{b_j,a_{j+1}}^* x_{j+1}` for `j < k`,
and `T.familyHom W x _` is the morphism `⌈x⌉ : [T] → W` sending `[L_i, y]` to `y^* x_i`.

In `Globular/TableSlots.lean`, `U.longSlot m i` is `slot_m(i)`, the sum of the weights `weight_m(b_j)`
over `j < i`, which are `0`, `1` or `2` according as `m < b_j`, `m = b_j` or `m > b_j`;
`Globe.sourceBit y` is `bit(y)`, `1` for a source face and `0` otherwise; and `U.cellSlot x` is
`slot(x)`, with `slot([L_i, y]) = slot_m(i) + bit(y)`. By `Table.cellSlot_injective`, two `m`-cells
with equal slots are equal. A superscript, as in `slot^{U_{≤q}}`, names the table. Finally,
`U.Cells m` is `[U]_m`, `U.cell (Sum.inl i) y` is `[L_i, y]`, `T.label (Sum.inl e)` is the long
label of `T` at `e`, an index in `Fin (w + 1)` is a natural number `e ≤ w`, and
`(U.truncMap q).app m` is the component of `ϱ_q` on `m`-cells.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

/-- The bound `p_e < k + 1` for every natural number `e`, so that `p_e` indexes a long vertex of
`U` in the truncation family. -/
theorem Table.keptPos_lt_succ_width (U : Table) (q e : Nat) : U.keptPos q e < U.width + 1 :=
  Nat.lt_succ_of_le (U.keptPos_le_width q e)

/-- The bound `min(a_{p_e}, q) ≤ a_{p_e}` for every natural number `e`, so that the morphism
`σ^=_{a'_e, a_{p_e}}` of the truncation family is defined. -/
theorem Table.truncate_long_le (U : Table) (q e : Nat) :
    min (U.longAt (U.keptPos q e)) q
      ≤ U.label (Sum.inl ⟨U.keptPos q e, U.keptPos_lt_succ_width q e⟩) :=
  Nat.le_trans (Nat.min_le_left _ _) (Nat.le_of_eq (U.longAt_of_lt _))

/-- **The truncation family** (blueprint `def:table-trunc-family`). For a table `U` of width `k`,
a natural number `q` and `e ≤ h`, the term at `e` of the truncation family of `U` at `q` is the
`a'_e`-cell `x_e = [L_{p_e}, σ^=_{a'_e, a_{p_e}}]` of `[U]`, where `a'_e = min(a_{p_e}, q)`. It is
`s_q(m_{p_e})` if `a_{p_e} > q` and `m_{p_e}` otherwise (`rem:table-trunc-family-cases`). -/
noncomputable def Table.truncCell (U : Table) (q : Nat) (e : Fin ((U.truncate q).width + 1)) :
    U.Cells ((U.truncate q).label (Sum.inl e)) :=
  U.cell (Sum.inl ⟨U.keptPos q e.val, U.keptPos_lt_succ_width q e.val⟩)
    (Globe.sourceOrId _ _ (U.truncate_long_le q e.val))

/-- The defining equation of `Table.truncCell`, for rewriting. -/
theorem Table.truncCell_def (U : Table) (q : Nat) (e : Fin ((U.truncate q).width + 1)) :
    U.truncCell q e = U.cell (Sum.inl ⟨U.keptPos q e.val, U.keptPos_lt_succ_width q e.val⟩)
      (Globe.sourceOrId _ _ (U.truncate_long_le q e.val)) := rfl

/-- The truncation family is a family (blueprint `def:table-trunc-family`, the claim of its proof
environment). For a table `U` and a natural number `q`, the tuple `(x_0, …, x_h)` is a family over
`U_{≤q}` in `[U]`: `σ_{b, a'_e}^* x_e = τ_{b, a'_{e+1}}^* x_{e+1}` for `e < h` and `b = b_{p_e}`. -/
theorem Table.isFamily_truncCell (U : Table) (q : Nat) :
    (U.truncate q).IsFamily U.cellSet (U.truncCell q) := by
  -- The two sides have the slots `slot_b(p_e) + 1` and `slot_b(p_{e+1})` (`lem:table-face-slot`),
  -- equal as the `b_j` with `p_e < j < p_{e+1}` are at least `q > b` and `b` has weight `1`.
  intro e
  have he : e.val < U.truncWidth q := e.isLt
  have hbq : U.shortAt (U.keptPos q e.val) < q := U.shortAt_keptPos_lt q he
  have hkw : U.keptPos q e.val < U.width := U.keptPos_lt_width q he
  have hlt : U.keptPos q e.val < U.keptPos q (e.val + 1) := U.keptPos_lt_succ q he
  have hflat : U.longSlot (U.shortAt (U.keptPos q e.val)) (U.keptPos q (e.val + 1))
      = U.longSlot (U.shortAt (U.keptPos q e.val)) (U.keptPos q e.val + 1) :=
    U.longSlot_eq_of_lt_short _ _ _ (Nat.succ_le_of_lt hlt) (fun j h1 h2 =>
      Nat.lt_of_lt_of_le hbq (U.le_shortAt_of_lt_keptPos q h2 (fun e' he' => by
        rw [← Nat.add_right_cancel he']
        exact Nat.lt_of_succ_le h1)))
  have hstep : U.longSlot (U.shortAt (U.keptPos q e.val)) (U.keptPos q e.val + 1)
      = U.longSlot (U.shortAt (U.keptPos q e.val)) (U.keptPos q e.val) + 1 := by
    rw [U.longSlot_succ, U.shortWeight_of_lt _ hkw]
    have hb : U.label (Sum.inr ⟨U.keptPos q e.val, hkw⟩) = U.shortAt (U.keptPos q e.val) :=
      (U.shortAt_of_lt hkw).symm
    rw [hb, levelWeight_self]
  refine U.cellSlot_injective _ ?_
  refine Eq.trans (U.cellSlot_face _ Globe.Face.sigma _ _)
    (Eq.trans ?_ (U.cellSlot_face _ Globe.Face.tau _ _).symm)
  exact Eq.trans hstep.symm hflat.symm

/-- **The truncation map** (blueprint `def:table-trunc-family`). For a table `U` and a natural
number `q`, the morphism of globular sets `ϱ_q = ⌈x⌉ : [U_{≤q}] → [U]` named by the truncation
family `x`. -/
noncomputable def Table.truncMap (U : Table) (q : Nat) :
    PresheafHom (U.truncate q).cellSet U.cellSet :=
  (U.truncate q).familyHom U.cellSet (U.truncCell q) (U.isFamily_truncCell q)

/-- The map `ϱ_q` sends the main disk of `U_{≤q}` at `e ≤ h` to `x_e`: `lem:table-family-hom` (a)
for the truncation family, as recorded in `rem:table-trunc-family-cases`. -/
theorem Table.truncMap_disk (U : Table) (q : Nat) (e : Fin ((U.truncate q).width + 1)) :
    (U.truncMap q).app _ ((U.truncate q).disk e) = U.truncCell q e :=
  (U.truncate q).familyHom_disk U.cellSet (U.truncCell q) (U.isFamily_truncCell q) e

/-- **Slots and the truncation map**, part (b) (blueprint `lem:table-trunc-slots`). For a table
`U`, natural numbers `m < q` and every `e ≤ h`, `slot^{U_{≤q}}_m(e) = slot_m(p_e)`. -/
theorem Table.longSlot_truncate_of_lt (U : Table) {q m : Nat} (hm : m < q) :
    ∀ {e : Nat}, e ≤ U.truncWidth q →
      (U.truncate q).longSlot m e = U.longSlot m (U.keptPos q e)
  -- Induction on `e`. The labels `b_j` with `j < p_0` or `p_e < j < p_{e+1}` are at least `q > m`
  -- (`lem:table-kept-blocks` (a)), so they have weight `0` at the level `m`.
  | 0, _ => (U.longSlot_eq_of_lt_short m 0 (U.keptPos q 0) (Nat.zero_le _) (fun _ _ h2 =>
      Nat.lt_of_lt_of_le hm (U.le_shortAt_of_lt_keptPos q h2
        (fun e' he' => absurd he'.symm (Nat.succ_ne_zero e'))))).symm
  | e + 1, he => by
    have he' : e < U.truncWidth q := Nat.lt_of_succ_le he
    have hkw : U.keptPos q e < U.width := U.keptPos_lt_width q he'
    have hflat : U.longSlot m (U.keptPos q (e + 1)) = U.longSlot m (U.keptPos q e + 1) :=
      U.longSlot_eq_of_lt_short m _ _ (Nat.succ_le_of_lt (U.keptPos_lt_succ q he'))
        (fun j h1 h2 => Nat.lt_of_lt_of_le hm (U.le_shortAt_of_lt_keptPos q h2 (fun e' he'' => by
          rw [← Nat.add_right_cancel he'']
          exact Nat.lt_of_succ_le h1)))
    rw [Table.longSlot_succ, U.longSlot_truncate_of_lt hm (Nat.le_of_lt he'),
      (U.truncate q).shortWeight_of_lt m he', hflat, U.longSlot_succ, U.shortWeight_of_lt m hkw,
      U.truncate_short, ← U.shortAt_of_lt hkw]

/-- **Slots and the truncation map**, part (c) (blueprint `lem:table-trunc-slots`). For a table
`U`, natural numbers `m < q` and every `m`-cell `y` of `[U_{≤q}]`,
`slot^U(ϱ_q(y)) = slot^{U_{≤q}}(y)`. -/
theorem Table.cellSlot_truncMap_of_lt (U : Table) {q m : Nat} (hm : m < q)
    (y : (U.truncate q).Cells m) :
    U.cellSlot ((U.truncMap q).app m y) = (U.truncate q).cellSlot y := by
  -- Write `y = [L_e, z]`. By parts (a) and (b), it remains to compare the source bits of
  -- `σ^=_{a'_e, a_{p_e}} ∘ z` and `z`; case split on `m < a'_e` or `m = a'_e`.
  refine Exists.elim ((U.truncate q).exists_long y) (fun e he =>
    Exists.elim he (fun z hz => ?_))
  rw [hz]
  show U.cellSlot (U.cell (Sum.inl ⟨U.keptPos q e.val, U.keptPos_lt_succ_width q e.val⟩)
      (Globe.comp (Globe.sourceOrId _ _ (U.truncate_long_le q e.val)) z))
    = (U.truncate q).cellSlot ((U.truncate q).cell (Sum.inl e) z)
  rw [U.cellSlot_long, (U.truncate q).cellSlot_long,
    U.longSlot_truncate_of_lt hm (Nat.le_of_lt_succ e.isLt)]
  refine congrArg (fun t => U.longSlot m (U.keptPos q e.val) + t) ?_
  cases Nat.lt_or_ge m ((U.truncate q).label (Sum.inl e)) with
  | inl hlt =>
    -- Case `m < a'_e`: `z` is a face `ε_{m, a'_e}`, and both bits are `bit(ε)`.
    refine Exists.elim (Globe.hom_eq_face_of_lt z hlt) (fun ε hε => ?_)
    rw [hε]
    exact Eq.trans (Globe.sourceBit_comp_face _ hlt ε) (Globe.sourceBit_face hlt ε).symm
  | inr hge =>
    -- Case `m = a'_e`: as `m < q`, `a'_e = a_{p_e}`; both morphisms are endomorphisms of `D_m`.
    have hma : m = min (U.longAt (U.keptPos q e.val)) q := Nat.le_antisymm (Globe.le_of_hom z) hge
    have hlq : U.longAt (U.keptPos q e.val) ≤ q := Nat.le_of_not_lt (fun hlt => by
      rw [Nat.min_eq_right (Nat.le_of_lt hlt)] at hma
      rw [hma] at hm
      exact Nat.lt_irrefl q hm)
    have hmL : m = U.label (Sum.inl ⟨U.keptPos q e.val, U.keptPos_lt_succ_width q e.val⟩) :=
      Eq.trans hma (Eq.trans (Nat.min_eq_left hlq) (U.longAt_of_lt _))
    exact Eq.trans (Globe.sourceBit_of_eq hmL _) (Globe.sourceBit_of_eq hma z).symm

/-- The inequality `p_e < p_{e+d+1}` whenever `e + d + 1 ≤ h`: `lem:table-kept-positions` (a)
applied `d + 1` times, as in the proof of `thm:table-trunc-map` (a). -/
theorem Table.keptPos_lt_of_lt (U : Table) (q : Nat) {e : Nat} :
    ∀ d : Nat, e + d + 1 ≤ U.truncWidth q → U.keptPos q e < U.keptPos q (e + d + 1)
  | 0, h => U.keptPos_lt_succ q (Nat.lt_of_succ_le h)
  | d + 1, h => Nat.lt_trans (U.keptPos_lt_of_lt q d (Nat.le_of_succ_le h))
      (U.keptPos_lt_succ q (Nat.lt_of_succ_le h))

/-- **Slots and the truncation map**, part (a) (blueprint `lem:table-trunc-slots`). For a table
`U`, natural numbers `q` and `m`, every `e ≤ h` and every morphism of globes `z : D_m → D_{a'_e}`,
`slot^U(ϱ_q([L_e, z])) = slot_m(p_e) + bit(σ^=_{a'_e, a_{p_e}} ∘ z)`. -/
theorem Table.cellSlot_truncMap_cell (U : Table) (q : Nat) {m : Nat}
    (e : Fin ((U.truncate q).width + 1)) (z : Globe.Hom m ((U.truncate q).label (Sum.inl e))) :
    U.cellSlot ((U.truncMap q).app m ((U.truncate q).cell (Sum.inl e) z))
      = U.longSlot m (U.keptPos q e.val)
        + Globe.sourceBit (Globe.comp (Globe.sourceOrId _ _ (U.truncate_long_le q e.val)) z) :=
  U.cellSlot_long ⟨U.keptPos q e.val, U.keptPos_lt_succ_width q e.val⟩ _

/-- **The truncation map**, part (a) (blueprint `thm:table-trunc-map`). For a table `U` and
natural numbers `q` and `m`, the map `ϱ_q : [U_{≤q}]_m → [U]_m` is injective. -/
theorem Table.truncMap_injective (U : Table) (q m : Nat) :
    Function.Injective ((U.truncMap q).app m) := by
  intro x x' hxx
  cases Nat.lt_or_ge m q with
  | inl hm =>
    -- Case `m < q`: the two cells have equal slots in `[U_{≤q}]` by `lem:table-trunc-slots` (c).
    refine (U.truncate q).cellSlot_injective m ?_
    rw [← U.cellSlot_truncMap_of_lt hm x, ← U.cellSlot_truncMap_of_lt hm x', hxx]
  | inr hge =>
    -- Case `m ≥ q`: `m ≤ dim U_{≤q} ≤ q` gives `m = q`; write the cells `[L_e, z]`, `[L_{e'}, z']`.
    have hqm : q = m :=
      (Nat.le_antisymm (Nat.le_trans ((U.truncate q).le_dim_of_cell x) (U.dim_truncate_le q))
        hge).symm
    subst hqm
    refine Exists.elim ((U.truncate q).exists_long x) (fun e he =>
      Exists.elim he (fun z hz => ?_))
    refine Exists.elim ((U.truncate q).exists_long x') (fun e' he' =>
      Exists.elim he' (fun z' hz' => ?_))
    rw [hz, hz'] at hxx
    rw [hz, hz']
    have hs := congrArg U.cellSlot hxx
    rw [U.cellSlot_truncMap_cell, U.cellSlot_truncMap_cell] at hs
    -- The claim of the blueprint proof: `slot_q(i_f) + 2 ≤ slot_q(i_{f'})` for `f < f' ≤ h`, as
    -- `b_{i_f} < q` has weight `2`. Source bits being at most `1`, it excludes `e ≠ e'`.
    have hsep : ∀ (f f' : Fin ((U.truncate q).width + 1)), f.val < f'.val →
        U.longSlot q (U.keptPos q f.val) + 2 ≤ U.longSlot q (U.keptPos q f'.val) := by
      intro f f' hff
      have hf : f.val < U.truncWidth q := Nat.lt_of_lt_of_le hff (Nat.le_of_lt_succ f'.isLt)
      have hkw : U.keptPos q f.val < U.width := U.keptPos_lt_width q hf
      have hb : U.label (Sum.inr ⟨U.keptPos q f.val, hkw⟩) < q := by
        rw [← U.shortAt_of_lt hkw]
        exact U.shortAt_keptPos_lt q hf
      have hstep : U.longSlot q (U.keptPos q f.val + 1) = U.longSlot q (U.keptPos q f.val) + 2 := by
        rw [U.longSlot_succ, U.shortWeight_of_lt q hkw, levelWeight_of_gt hb]
      refine Exists.elim (Nat.exists_eq_add_of_lt hff) (fun d hd => ?_)
      have hlt : U.keptPos q f.val < U.keptPos q f'.val := by
        rw [hd]
        exact U.keptPos_lt_of_lt q d (Eq.subst (motive := fun t => t ≤ U.truncWidth q) hd
          (Nat.le_of_lt_succ f'.isLt))
      rw [← hstep]
      exact U.longSlot_mono q _ _ (Nat.succ_le_of_lt hlt)
    have hee : e = e' := by
      refine Fin.ext ?_
      cases Nat.lt_trichotomy e.val e'.val with
      | inl hlt =>
        have h1 := hsep e e' hlt
        have h2 := Globe.sourceBit_le_one
          (Globe.comp (Globe.sourceOrId _ _ (U.truncate_long_le q e.val)) z)
        exact absurd (Eq.subst (motive := fun t => t ≤ U.longSlot q (U.keptPos q e.val) + 1) hs
          (Nat.add_le_add_left h2 _)) (Nat.not_le_of_gt (Nat.lt_of_lt_of_le
            (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h1) (Nat.le_add_right _ _)))
      | inr hge' =>
        cases hge' with
        | inl heq => exact heq
        | inr hgt =>
          have h1 := hsep e' e hgt
          have h2 := Globe.sourceBit_le_one
            (Globe.comp (Globe.sourceOrId _ _ (U.truncate_long_le q e'.val)) z')
          exact absurd (Eq.subst (motive := fun t => t ≤ U.longSlot q (U.keptPos q e'.val) + 1)
            hs.symm (Nat.add_le_add_left h2 _)) (Nat.not_le_of_gt (Nat.lt_of_lt_of_le
              (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h1) (Nat.le_add_right _ _)))
    subst hee
    -- With `e = e'`, the morphisms `z` and `z'` are endomorphisms of `D_q`, hence equal.
    have hdim : q = (U.truncate q).label (Sum.inl e) :=
      Nat.le_antisymm (Globe.le_of_hom z) (Nat.le_trans ((U.truncate q).label_le_dim e)
        (Nat.le_trans (U.dim_truncate_le q) hge))
    exact congrArg ((U.truncate q).cell (Sum.inl e)) (Globe.hom_eq_of_dim_eq hdim z z')

/-- **The truncation map**, part (b) (blueprint `thm:table-trunc-map`). For a table `U`, natural
numbers `m < q` and every cell `x` of `[U]_m`, there is a cell `y` of `[U_{≤q}]_m` with
`ϱ_q(y) = x`. -/
theorem Table.truncMap_surjective_of_lt (U : Table) (q : Nat) {m : Nat} (hm : m < q)
    (x : U.Cells m) : ∃ y : (U.truncate q).Cells m, (U.truncMap q).app m y = x := by
  -- Write `x = [L_i, y_0]` and take `e ≤ h` with `i ≤ p_e` and `b_j ≥ q` for `i ≤ j < p_e`
  -- (`lem:table-kept-blocks` (b)). Then `slot_m(p_e) = slot_m(i)`, and `p_e = i` or `a_{p_e} > q`.
  refine Exists.elim (U.exists_long x) (fun i hi => Exists.elim hi (fun y0 hy0 => ?_))
  refine Exists.elim (U.exists_keptPos_block q i.isLt) (fun e he => ?_)
  have heF : e < (U.truncate q).width + 1 := Nat.lt_succ_of_le he.left
  have hflat : U.longSlot m (U.keptPos q e) = U.longSlot m i.val :=
    U.longSlot_eq_of_lt_short m i.val _ he.right.left
      (fun j h1 h2 => Nat.lt_of_lt_of_le hm (he.right.right j h1 h2))
  have hke : U.keptPos q e = i.val ∨ q < U.longAt (U.keptPos q e) := by
    cases Nat.eq_or_lt_of_le he.right.left with
    | inl heq => exact Or.inl heq.symm
    | inr hlt =>
      refine Or.inr (Exists.elim (Nat.exists_eq_add_of_lt hlt) (fun d hd => ?_))
      have hjw : i.val + d < U.width := by
        have h1 : i.val + d + 1 ≤ U.width := by
          rw [← hd]
          exact U.keptPos_le_width q e
        exact Nat.lt_of_succ_le h1
      have hb : q ≤ U.shortAt (i.val + d) := he.right.right (i.val + d) (Nat.le_add_right _ _)
        (by rw [hd]; exact Nat.lt_succ_self _)
      rw [hd]
      exact Nat.lt_of_le_of_lt hb (U.shortAt_lt_longAt_succ hjw)
  cases Nat.lt_or_ge m (U.label (Sum.inl i)) with
  | inl hlt =>
    -- Case `m < a_i`: `y_0` is a face `ε_{m, a_i}`; take `y = [L_e, ε_{m, a'_e}]`.
    refine Exists.elim (Globe.hom_eq_face_of_lt y0 hlt) (fun ε hε => ?_)
    have hlong : m < U.longAt (U.keptPos q e) := by
      cases hke with
      | inl hk => rw [hk, U.longAt_of_lt i.isLt]; exact hlt
      | inr hk => exact Nat.lt_trans hm hk
    have hlt' : m < (U.truncate q).label (Sum.inl ⟨e, heF⟩) := Nat.lt_min.mpr ⟨hlong, hm⟩
    refine ⟨(U.truncate q).cell (Sum.inl ⟨e, heF⟩) (Globe.face m _ hlt' ε), ?_⟩
    refine U.cellSlot_injective m ?_
    rw [U.cellSlot_truncMap_cell, hy0, hε, U.cellSlot_long, Globe.sourceBit_face]
    exact Eq.trans (congrArg (fun t => U.longSlot m (U.keptPos q e) + t)
      (Globe.sourceBit_comp_face _ hlt' ε)) (congrArg (fun t => t + ε.bit) hflat)
  | inr hge =>
    -- Case `m = a_i`: `p_e = i` and `a'_e = m`; take the main disk `y = [L_e, σ^=_{m, a'_e}]`.
    have hmi : m = U.label (Sum.inl i) := Nat.le_antisymm (Globe.le_of_hom y0) hge
    have hk : U.keptPos q e = i.val := by
      cases Nat.eq_or_lt_of_le he.right.left with
      | inl heq => exact heq.symm
      | inr hlt =>
        have hiw : i.val < U.width := Nat.lt_of_lt_of_le hlt (U.keptPos_le_width q e)
        have hb : q ≤ U.shortAt i.val := he.right.right i.val (Nat.le_refl _) hlt
        have hb' : U.shortAt i.val < m := by
          have h := U.shortAt_lt_longAt hiw
          rw [U.longAt_of_lt i.isLt, ← hmi] at h
          exact h
        exact absurd (Nat.lt_of_lt_of_le (Nat.lt_trans hb' hm) hb) (Nat.lt_irrefl _)
    have hmk : m = U.label (Sum.inl ⟨U.keptPos q e, U.keptPos_lt_succ_width q e⟩) := by
      rw [← U.longAt_of_lt, hk, U.longAt_of_lt i.isLt]
      exact hmi
    have hlk : U.longAt (U.keptPos q e) = m := Eq.trans (U.longAt_of_lt _) hmk.symm
    have hma : m = (U.truncate q).label (Sum.inl ⟨e, heF⟩) := by
      show m = min (U.longAt (U.keptPos q e)) q
      rw [hlk, Nat.min_eq_left (Nat.le_of_lt hm)]
    refine ⟨(U.truncate q).cell (Sum.inl ⟨e, heF⟩) (Globe.sourceOrId _ _ (Nat.le_of_eq hma)), ?_⟩
    refine U.cellSlot_injective m ?_
    rw [U.cellSlot_truncMap_cell, hy0, U.cellSlot_long, Globe.sourceBit_of_eq hmi y0]
    exact Eq.trans (congrArg (fun t => U.longSlot m (U.keptPos q e) + t)
      (Globe.sourceBit_of_eq hmk _)) (congrArg (fun t => t + 0) hflat)

end HomotopyHypothesis.Globular
