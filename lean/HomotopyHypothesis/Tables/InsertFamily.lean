import HomotopyHypothesis.Tables.InsertDisksFamily

/-!
# Families over a table with inserted disks

Let `T` be a table of width `k`, `D` insertion data for `T` with level `d` and numbers `N(p)`, and
`W` a globular set. The combined family `x'` over `insert(T; D)` of cells `x_j ∈ W_{a_j}` and
`z_{p,i} ∈ W_{d+1}` (`p ≤ k`, `i < N(p)`) has `x_j` at the old position of `j` and `z_{p,i}` at
the inserted position `(p, i)`. It is a family when `x` is one, `s_d(z_{p,0}) = t_d(x_p)` and
`s_d(z_{p,i+1}) = t_d(z_{p,i})`, and then `⌈x'⌉` sends `m̄_j` to `x_j` and `m̃_{p,i}` to `z_{p,i}`.
The file formalizes def:table-insert-family, thm:table-insert-disks-family,
def:table-insert-disks-fewer and cor:table-insert-disks-fewer (sec:tablecells-operations).

The cells `z_{p,i}` are a function of `p`, `i` and a proof of `i < N(p)`. The value of `x'` at
`P` is read at `p = blockOf P` and `o = P - offset(p)`; the proofs name it `insertAt` at `p` and
`o`, and its values at old and inserted positions follow by substituting equations for `p` and
`o` (`insertAt_congr`), with no transport. The gluing equation at `J` lives in the dimension of
the short label at `J`, equal to `d` or `b_j` only by lem:table-insert-disks-short, and
`gsFace_dim_congr` carries it along that equality.

## Background

For `j < n`, the face `ε_{j,n}^* w` of an `n`-cell `w` is `gsFace W h ε w` (def:gs-faces), and
`s_j(w)`, `t_j(w)` are its cases `ε = σ, τ`. For `m ≤ a`, the morphism `Globe.sourceOrId m a` is
`σ^=_{m,a}`: the face `σ_{m,a}` if `m < a` and the identity if `m = a` (`Globular/GlobeCases.lean`).
A family over `T` in `W` (`Table.IsFamily`, def:table-family) is a tuple of cells `x_i ∈ W_{a_i}`
with `σ_{b_j,a_j}^* x_j = τ_{b_j,a_{j+1}}^* x_{j+1}` for `j < k`, and `Table.familyHom` is the
morphism `⌈x⌉ : [T] → W` it names (def:table-family-map). Insertion data (`Table.InsertDisksData`,
def:table-insert-data) are a level `d` and numbers `N(p)` (`count p`); the block of `p` consists of
the numbers `offset(p) + o` with `o ≤ N(p)`, and `blockOf P` is the `p` whose block contains `P`;
the long label of `insert(T; D)` there is `d + 1` if `o < N(p)` and `a_p` (`T.longAt p`) if
`o = N(p)` (def:table-insert-labels). The old disk `m̄_j` (`oldDisk`) and the inserted disk
`m̃_{p,i}` (`newDisk`) are the main disks at the old position `offset(j) + N(j)` (`oldPos`) and
the inserted position `offset(p) + N(p) - 1 - i` (`newPos`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

/-- For natural numbers `a = b`, cells `w ∈ W_c`, `w' ∈ W_{c'}` and labels `e, e'`: if
`e_{b,c}^* w = e'_{b,c'}^* w'`, then `e_{a,c}^* w = e'_{a,c'}^* w'`. It carries an equation of faces
along an equality of dimensions that holds only by a lemma. -/
theorem gsFace_dim_congr (W : Presheaf Globe.category) {a b c c' : Nat} (hab : a = b)
    {h : a < c} {h' : a < c'} {hb : b < c} {hb' : b < c'} {e e' : Globe.Face} {w : W.obj c}
    {w' : W.obj c'} (H : gsFace W hb e w = gsFace W hb' e' w') :
    gsFace W h e w = gsFace W h' e' w' := by
  subst hab
  exact H

namespace Table.InsertDisksData

variable {T : Table}

/-- The position `blockOf P` of `T` whose block contains `P` is less than `k + 1`, so that it
indexes a position of `T`. -/
theorem blockOf_lt (D : T.InsertDisksData) (P : Nat) : D.blockOf P < T.width + 1 :=
  Nat.lt_succ_of_le (D.blockOf_le P)

/-- For natural numbers `o < N`, the number `N - 1 - o` is less than `N`: the bound needed for the
inserted position `(p, N(p) - 1 - o)`. -/
theorem sub_one_sub_lt {N o : Nat} (h : o < N) : N - 1 - o < N :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _)
    (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le o) h) Nat.one_pos)

/-- The value of the combined family at `offset(b) + o`, `b ≤ k`, as a cell of the dimension `L`
that `hL` says is the long label there: `(σ^=_{L,d+1})^* z_{b,N(b)-1-o}` if `o < N(b)`, and
`(σ^=_{L,a_b})^* x_b` otherwise. The identity `σ^=` replaces a transport along `hL`. -/
noncomputable def insertAt (D : T.InsertDisksData) (W : Presheaf Globe.category)
    (x : (i : Fin (T.width + 1)) → W.obj (T.label (Sum.inl i)))
    (z : (p : Fin (T.width + 1)) → (i : Nat) → i < D.count p.val → W.obj (D.level + 1))
    (L b : Nat) (hb : b < T.width + 1) (o : Nat)
    (hL : L = if o < D.count b then D.level + 1 else T.longAt b) : W.obj L :=
  if h : o < D.count b then
    W.restrict (Globe.sourceOrId L (D.level + 1) (Nat.le_of_eq (Eq.trans hL (ite_eq_left h))))
      (z ⟨b, hb⟩ (D.count b - 1 - o) (sub_one_sub_lt h))
  else
    W.restrict (Globe.sourceOrId L (T.label (Sum.inl ⟨b, hb⟩))
      (Nat.le_of_eq (Eq.trans hL (Eq.trans (ite_eq_right h) (T.longAt_of_lt hb))))) (x ⟨b, hb⟩)

/-- If `b = b'` and `o = o'`, the values `insertAt` at `(b, o)` and `(b', o')` agree; the proof
substitutes the two equations. -/
theorem insertAt_congr (D : T.InsertDisksData) (W : Presheaf Globe.category)
    (x : (i : Fin (T.width + 1)) → W.obj (T.label (Sum.inl i)))
    (z : (p : Fin (T.width + 1)) → (i : Nat) → i < D.count p.val → W.obj (D.level + 1))
    (L : Nat) {b b' o o' : Nat} (hbb : b = b') (hoo : o = o') (hb : b < T.width + 1)
    (hb' : b' < T.width + 1) (hL : L = if o < D.count b then D.level + 1 else T.longAt b)
    (hL' : L = if o' < D.count b' then D.level + 1 else T.longAt b') :
    D.insertAt W x z L b hb o hL = D.insertAt W x z L b' hb' o' hL' := by
  subst hbb
  subst hoo
  rfl

/-- At the old position `offset(j) + N(j)` of `j ≤ k`, the value `insertAt` is
`(σ^=_{L,a_j})^* x_j`. -/
theorem insertAt_old (D : T.InsertDisksData) (W : Presheaf Globe.category)
    (x : (i : Fin (T.width + 1)) → W.obj (T.label (Sum.inl i)))
    (z : (p : Fin (T.width + 1)) → (i : Nat) → i < D.count p.val → W.obj (D.level + 1))
    (L : Nat) (j : Fin (T.width + 1))
    (hL : L = if D.count j.val < D.count j.val then D.level + 1 else T.longAt j.val)
    (hle : L ≤ T.label (Sum.inl j)) :
    D.insertAt W x z L j.val j.isLt (D.count j.val) hL
      = W.restrict (Globe.sourceOrId L (T.label (Sum.inl j)) hle) (x j) :=
  dite_eq_right (Nat.lt_irrefl _)

/-- At the inserted position `offset(p) + (N(p) - 1 - i)`, for `p ≤ k` and `i < N(p)`, the value
`insertAt` is `(σ^=_{L,d+1})^* z_{p,i}`. -/
theorem insertAt_new (D : T.InsertDisksData) (W : Presheaf Globe.category)
    (x : (i : Fin (T.width + 1)) → W.obj (T.label (Sum.inl i)))
    (z : (p : Fin (T.width + 1)) → (i : Nat) → i < D.count p.val → W.obj (D.level + 1))
    (L : Nat) (p : Fin (T.width + 1)) (i : Nat) (hi : i < D.count p.val)
    (hL : L = if D.count p.val - 1 - i < D.count p.val then D.level + 1 else T.longAt p.val)
    (hle : L ≤ D.level + 1) :
    D.insertAt W x z L p.val p.isLt (D.count p.val - 1 - i) hL
      = W.restrict (Globe.sourceOrId L (D.level + 1) hle) (z p i hi) := by
  have key : ∀ (k : Nat) (hk : k < D.count p.val), k = i →
      W.restrict (Globe.sourceOrId L (D.level + 1) hle) (z p k hk)
        = W.restrict (Globe.sourceOrId L (D.level + 1) hle) (z p i hi) := by
    intro k hk hki
    subst hki
    rfl
  refine Eq.trans (dite_eq_left (sub_one_sub_lt hi)) ?_
  exact key _ _ (Nat.sub_sub_self (Nat.le_sub_of_add_le (Nat.succ_le_of_lt hi)))

/-- The combined family over an insertion (blueprint def:table-insert-family): at a position `P`,
with `p = blockOf P`, `o = P - offset(p)` and `a` the long label at `P`, the cell
`(σ^=_{a,d+1})^* z_{p,N(p)-1-o}` if `o < N(p)` and `(σ^=_{a,a_p})^* x_p` otherwise, along identities
(values at old and inserted positions: `insertFamily_oldPos`, `insertFamily_newPos`). -/
noncomputable def insertFamily (D : T.InsertDisksData) (W : Presheaf Globe.category)
    (x : (i : Fin (T.width + 1)) → W.obj (T.label (Sum.inl i)))
    (z : (p : Fin (T.width + 1)) → (i : Nat) → i < D.count p.val → W.obj (D.level + 1)) :
    (P : Fin ((T.insertDisks D).width + 1)) → W.obj ((T.insertDisks D).label (Sum.inl P)) :=
  fun P =>
    if h : P.val - D.offset (D.blockOf P.val) < D.count (D.blockOf P.val) then
      W.restrict (Globe.sourceOrId _ (D.level + 1) (Nat.le_of_eq (ite_eq_left h)))
        (z ⟨D.blockOf P.val, D.blockOf_lt P.val⟩
          (D.count (D.blockOf P.val) - 1 - (P.val - D.offset (D.blockOf P.val))) (sub_one_sub_lt h))
    else
      W.restrict (Globe.sourceOrId _ (T.label (Sum.inl ⟨D.blockOf P.val, D.blockOf_lt P.val⟩))
          (Nat.le_of_eq (Eq.trans (ite_eq_right h) (T.longAt_of_lt (D.blockOf_lt P.val)))))
        (x ⟨D.blockOf P.val, D.blockOf_lt P.val⟩)

/-- At a position `P = offset(p) + o` with `p ≤ k` and `o ≤ N(p)`, the combined family is
`insertAt` at `p` and `o`, in place of the decoding of `P` by `blockOf`. -/
theorem insertFamily_eq_of (D : T.InsertDisksData) (W : Presheaf Globe.category)
    (x : (i : Fin (T.width + 1)) → W.obj (T.label (Sum.inl i)))
    (z : (p : Fin (T.width + 1)) → (i : Nat) → i < D.count p.val → W.obj (D.level + 1))
    (P : Fin ((T.insertDisks D).width + 1)) {p o : Nat} (hp : p < T.width + 1)
    (ho : o ≤ D.count p) (hP : P.val = D.offset p + o) :
    D.insertFamily W x z P = D.insertAt W x z _ p hp o (by
      show D.longLabel P.val = _
      rw [hP]
      exact D.longLabel_offset_add hp ho) := by
  have hb : D.blockOf P.val = p := by
    rw [hP]
    exact D.blockOf_offset_add hp ho
  have hpl : P.val - D.offset (D.blockOf P.val) = o := by
    rw [hb, hP]
    exact Nat.add_sub_cancel_left _ _
  exact D.insertAt_congr W x z _ hb hpl (D.blockOf_lt P.val) hp rfl _

/-- At the old position `P` of `j ≤ k`, the combined family is `(σ^=_{a,a_j})^* x_j`, where `a` is
the long label at `P`; the morphism is the identity since `a = a_j` (lem:table-insert-disks-long).
-/
theorem insertFamily_oldPos (D : T.InsertDisksData) (W : Presheaf Globe.category)
    (x : (i : Fin (T.width + 1)) → W.obj (T.label (Sum.inl i)))
    (z : (p : Fin (T.width + 1)) → (i : Nat) → i < D.count p.val → W.obj (D.level + 1))
    (P : Fin ((T.insertDisks D).width + 1)) (j : Fin (T.width + 1)) (hP : P = D.oldPos j)
    (hle : (T.insertDisks D).label (Sum.inl P) ≤ T.label (Sum.inl j)) :
    D.insertFamily W x z P = W.restrict (Globe.sourceOrId _ _ hle) (x j) :=
  Eq.trans (D.insertFamily_eq_of W x z P j.isLt (Nat.le_refl _) (congrArg Fin.val hP))
    (D.insertAt_old W x z _ j _ hle)

/-- At the inserted position `P = (p, i)`, the combined family is `(σ^=_{a,d+1})^* z_{p,i}`, where
`a` is the long label at `P`; the morphism is the identity since `a = d + 1`
(lem:table-insert-disks-long). -/
theorem insertFamily_newPos (D : T.InsertDisksData) (W : Presheaf Globe.category)
    (x : (i : Fin (T.width + 1)) → W.obj (T.label (Sum.inl i)))
    (z : (p : Fin (T.width + 1)) → (i : Nat) → i < D.count p.val → W.obj (D.level + 1))
    (P : Fin ((T.insertDisks D).width + 1)) (p : Fin (T.width + 1)) (i : Nat)
    (hi : i < D.count p.val) (hP : P = D.newPos p i hi)
    (hle : (T.insertDisks D).label (Sum.inl P) ≤ D.level + 1) :
    D.insertFamily W x z P = W.restrict (Globe.sourceOrId _ _ hle) (z p i hi) :=
  Eq.trans (D.insertFamily_eq_of W x z P p.isLt (Nat.le_of_lt (sub_one_sub_lt hi))
    (Eq.trans (congrArg Fin.val hP) (D.newPos_val p i hi))) (D.insertAt_new W x z _ p i hi _ hle)

/-- Families over a table with inserted disks (blueprint thm:table-insert-disks-family, gluing
equations). Let `T` be a table of width `k`, `D` insertion data for `T` with level `d` and numbers
`N(p)`, `W` a globular set, `x` a family over `T` in `W` (`hx`), and `z_{p,i} ∈ W_{d+1}` cells for
`p ≤ k` and `i < N(p)` with `s_d(z_{p,0}) = t_d(x_p)` whenever `N(p) > 0` (`h0`) and
`s_d(z_{p,i+1}) = t_d(z_{p,i})` whenever `i + 1 < N(p)` (`h1`). Then the combined family `x'` is a
family over `insert(T; D)` in `W`. -/
theorem isFamily_insertFamily (D : T.InsertDisksData) (W : Presheaf Globe.category)
    {x : (i : Fin (T.width + 1)) → W.obj (T.label (Sum.inl i))} (hx : T.IsFamily W x)
    (z : (p : Fin (T.width + 1)) → (i : Nat) → i < D.count p.val → W.obj (D.level + 1))
    (h0 : ∀ (p : Fin (T.width + 1)) (hp : 0 < D.count p.val),
      gsFace W (Nat.lt_succ_self _) Globe.Face.sigma (z p 0 hp)
        = gsFace W (D.long_gt p.val p.isLt hp) Globe.Face.tau (x p))
    (h1 : ∀ (p : Fin (T.width + 1)) (i : Nat) (hi : i + 1 < D.count p.val),
      gsFace W (Nat.lt_succ_self _) Globe.Face.sigma (z p (i + 1) hi)
        = gsFace W (Nat.lt_succ_self _) Globe.Face.tau (z p i (Nat.lt_of_succ_lt hi))) :
    (T.insertDisks D).IsFamily W (D.insertFamily W x z) := by
  -- The gluing equation at `J`, by the cases of lem:table-insert-disks-cases for `J`.
  intro J
  cases D.pos_cases J.castSucc with
  | inr hnew =>
    -- Case 1: `J` is the inserted position `(p, i)`, the short label is `d`, `x'_J = z_{p,i}`.
    refine Exists.elim hnew (fun p hp => Exists.elim hp (fun i hi' =>
      Exists.elim hi' (fun hi hJ => ?_)))
    have hJv : J.val = (D.newPos p i hi).val := congrArg Fin.val hJ
    have hlab : (T.insertDisks D).label (Sum.inr J) = D.level := by
      show D.shortLabel J.val = D.level
      rw [hJv]
      exact D.short_newPos p i hi
    have hle1 : (T.insertDisks D).label (Sum.inl J.castSucc) ≤ D.level + 1 :=
      Nat.le_of_eq (Eq.trans (congrArg (fun P => (T.insertDisks D).label (Sum.inl P)) hJ)
        (D.long_newPos p i hi))
    refine Eq.trans (congrArg (gsFace W _ Globe.Face.sigma)
      (D.insertFamily_newPos W x z J.castSucc p i hi hJ hle1)) ?_
    refine Eq.trans (gsFace_restrict_sourceOrId W hle1 _ Globe.Face.sigma (z p i hi)) ?_
    cases i with
    | zero =>
      -- The position `J + 1` is the old position of `p`, and the equation is `h0`.
      have hJs : J.succ = D.oldPos p := Fin.ext (Eq.trans (congrArg (fun t => t + 1) hJv)
        (D.newPos_zero_succ_val p hi))
      have hle2 : (T.insertDisks D).label (Sum.inl J.succ) ≤ T.label (Sum.inl p) :=
        Nat.le_of_eq (Eq.trans (congrArg (fun P => (T.insertDisks D).label (Sum.inl P)) hJs)
          (D.long_oldPos p))
      refine Eq.trans ?_ (congrArg (gsFace W _ Globe.Face.tau)
        (D.insertFamily_oldPos W x z J.succ p hJs hle2)).symm
      refine Eq.trans ?_ (gsFace_restrict_sourceOrId W hle2 _ Globe.Face.tau (x p)).symm
      exact gsFace_dim_congr W hlab (h0 p hi)
    | succ i' =>
      -- The position `J + 1` is the inserted position `(p, i')`, and the equation is `h1`.
      have hJs : J.succ = D.newPos p i' (Nat.lt_of_succ_lt hi) :=
        Fin.ext (Eq.trans (congrArg (fun t => t + 1) hJv) (D.newPos_succ_val p i' hi))
      have hle2 : (T.insertDisks D).label (Sum.inl J.succ) ≤ D.level + 1 :=
        Nat.le_of_eq (Eq.trans (congrArg (fun P => (T.insertDisks D).label (Sum.inl P)) hJs)
          (D.long_newPos p i' (Nat.lt_of_succ_lt hi)))
      refine Eq.trans ?_ (congrArg (gsFace W _ Globe.Face.tau)
        (D.insertFamily_newPos W x z J.succ p i' (Nat.lt_of_succ_lt hi) hJs hle2)).symm
      refine Eq.trans ?_
        (gsFace_restrict_sourceOrId W hle2 _ Globe.Face.tau (z p i' (Nat.lt_of_succ_lt hi))).symm
      exact gsFace_dim_congr W hlab (h1 p i' hi)
  | inl hold =>
    -- Case 2: `J` is the old position of `j < k`, the short label is `b_j`, `x'_J = x_j`.
    refine Exists.elim hold (fun j hJ => ?_)
    have hJv : J.val = (D.oldPos j).val := congrArg Fin.val hJ
    have hjw : j.val < T.width := D.lt_width_of_lt_insertWidth j.isLt
      (Eq.subst (motive := fun t => t < D.insertWidth) hJv J.isLt)
    have hlab : (T.insertDisks D).label (Sum.inr J) = T.label (Sum.inr ⟨j.val, hjw⟩) := by
      show D.shortLabel J.val = _
      rw [hJv]
      exact D.short_oldPos ⟨j.val, hjw⟩
    have hle1 : (T.insertDisks D).label (Sum.inl J.castSucc) ≤ T.label (Sum.inl j) :=
      Nat.le_of_eq (Eq.trans (congrArg (fun P => (T.insertDisks D).label (Sum.inl P)) hJ)
        (D.long_oldPos j))
    refine Eq.trans (congrArg (gsFace W _ Globe.Face.sigma)
      (D.insertFamily_oldPos W x z J.castSucc j hJ hle1)) ?_
    refine Eq.trans (gsFace_restrict_sourceOrId W hle1 _ Globe.Face.sigma (x j)) ?_
    have hj1 : j.val + 1 < T.width + 1 := Nat.succ_lt_succ hjw
    have hJs1 : J.succ.val = D.offset (j.val + 1) := congrArg (fun t => t + 1) hJv
    by_cases hc : D.count (j.val + 1) = 0
    -- If `N(j + 1) = 0`, then `J + 1` is the old position of `j + 1`: the gluing equation of `x`.
    · have hJs : J.succ = D.oldPos ⟨j.val + 1, hj1⟩ :=
        Fin.ext (Eq.trans hJs1 (D.oldPos_val_of_count_eq_zero ⟨j.val + 1, hj1⟩ hc).symm)
      have hle2 : (T.insertDisks D).label (Sum.inl J.succ) ≤ T.label (Sum.inl ⟨j.val + 1, hj1⟩) :=
        Nat.le_of_eq (Eq.trans (congrArg (fun P => (T.insertDisks D).label (Sum.inl P)) hJs)
          (D.long_oldPos ⟨j.val + 1, hj1⟩))
      refine Eq.trans ?_ (congrArg (gsFace W _ Globe.Face.tau)
        (D.insertFamily_oldPos W x z J.succ ⟨j.val + 1, hj1⟩ hJs hle2)).symm
      refine Eq.trans ?_
        (gsFace_restrict_sourceOrId W hle2 _ Globe.Face.tau (x ⟨j.val + 1, hj1⟩)).symm
      exact gsFace_dim_congr W hlab (hx ⟨j.val, hjw⟩)
    -- If `N(j + 1) > 0`, then `J + 1` is the inserted position `(j + 1, N(j + 1) - 1)`. Since
    -- `b_j < d < a_{j+1}`, lem:gs-path-lower-faces along `z_{j+1,·}` gives
    -- `t_{b_j}(z_{j+1,N(j+1)-1}) = t_{b_j}(x_{j+1})`; then the gluing equation of `x` at `j`.
    · have hpos : 0 < D.count (j.val + 1) := Nat.pos_of_ne_zero hc
      have hlast : D.count (⟨j.val + 1, hj1⟩ : Fin (T.width + 1)).val - 1
          < D.count (⟨j.val + 1, hj1⟩ : Fin (T.width + 1)).val := Nat.sub_lt hpos Nat.one_pos
      have hJs : J.succ = D.newPos ⟨j.val + 1, hj1⟩ _ hlast :=
        Fin.ext (Eq.trans hJs1 (D.newPos_last_val ⟨j.val + 1, hj1⟩ hpos).symm)
      have hle2 : (T.insertDisks D).label (Sum.inl J.succ) ≤ D.level + 1 :=
        Nat.le_of_eq (Eq.trans (congrArg (fun P => (T.insertDisks D).label (Sum.inl P)) hJs)
          (D.long_newPos ⟨j.val + 1, hj1⟩ _ hlast))
      refine Eq.trans ?_ (congrArg (gsFace W _ Globe.Face.tau)
        (D.insertFamily_newPos W x z J.succ ⟨j.val + 1, hj1⟩ _ hlast hJs hle2)).symm
      refine Eq.trans ?_
        (gsFace_restrict_sourceOrId W hle2 _ Globe.Face.tau (z ⟨j.val + 1, hj1⟩ _ hlast)).symm
      have hcd : T.label (Sum.inr ⟨j.val, hjw⟩) < D.level := D.short_lt j.val hjw hpos
      have hpath := gsFace_path_eq W hcd (D.long_gt (j.val + 1) hj1 hpos) (x ⟨j.val + 1, hj1⟩)
        (D.count (j.val + 1)) (z ⟨j.val + 1, hj1⟩) (fun hN => h0 ⟨j.val + 1, hj1⟩ hN)
        (fun i hi => h1 ⟨j.val + 1, hj1⟩ i hi) Globe.Face.tau _ hlast
      exact gsFace_dim_congr W hlab (Eq.trans (hx ⟨j.val, hjw⟩) hpath.symm)

/-- Families over a table with inserted disks (blueprint thm:table-insert-disks-family, old
disks). Under the hypotheses `hx`, `h0`, `h1` of `isFamily_insertFamily` (`x` a family over `T`,
`s_d(z_{p,0}) = t_d(x_p)` and `s_d(z_{p,i+1}) = t_d(z_{p,i})`), the morphism
`⌈x'⌉ : [insert(T; D)] → W` sends the old disk `m̄_j` to `x_j`, for every position `j ≤ k`. -/
theorem familyHom_insertFamily_old (D : T.InsertDisksData) (W : Presheaf Globe.category)
    {x : (i : Fin (T.width + 1)) → W.obj (T.label (Sum.inl i))} (hx : T.IsFamily W x)
    (z : (p : Fin (T.width + 1)) → (i : Nat) → i < D.count p.val → W.obj (D.level + 1))
    (h0 : ∀ (p : Fin (T.width + 1)) (hp : 0 < D.count p.val),
      gsFace W (Nat.lt_succ_self _) Globe.Face.sigma (z p 0 hp)
        = gsFace W (D.long_gt p.val p.isLt hp) Globe.Face.tau (x p))
    (h1 : ∀ (p : Fin (T.width + 1)) (i : Nat) (hi : i + 1 < D.count p.val),
      gsFace W (Nat.lt_succ_self _) Globe.Face.sigma (z p (i + 1) hi)
        = gsFace W (Nat.lt_succ_self _) Globe.Face.tau (z p i (Nat.lt_of_succ_lt hi)))
    (j : Fin (T.width + 1)) :
    ((T.insertDisks D).familyHom W (D.insertFamily W x z)
      (D.isFamily_insertFamily W hx z h0 h1)).app _ (D.oldDisk j) = x j := by
  have hle : (T.insertDisks D).label (Sum.inl (D.oldPos j)) ≤ T.label (Sum.inl j) :=
    Nat.le_of_eq (D.long_oldPos j)
  -- Both the old disk and `x'` there carry a restriction along `σ^=`; the composite of the two
  -- morphisms is an endomorphism of a globe, hence the identity (lem:globe-hom).
  show W.restrict _ (D.insertFamily W x z (D.oldPos j)) = x j
  rw [D.insertFamily_oldPos W x z (D.oldPos j) j rfl hle]
  refine Eq.trans (W.restrict_comp _ _ (x j)).symm ?_
  refine Eq.trans (congrArg (fun f => W.restrict f (x j)) (Globe.eq_id _ _)) ?_
  exact W.restrict_id _ (x j)

/-- Families over a table with inserted disks (blueprint thm:table-insert-disks-family, inserted
disks). Under the hypotheses `hx`, `h0`, `h1` of `isFamily_insertFamily`, the morphism
`⌈x'⌉ : [insert(T; D)] → W` sends the inserted disk `m̃_{p,i}` to `z_{p,i}`, for `p ≤ k` and
`i < N(p)`. -/
theorem familyHom_insertFamily_new (D : T.InsertDisksData) (W : Presheaf Globe.category)
    {x : (i : Fin (T.width + 1)) → W.obj (T.label (Sum.inl i))} (hx : T.IsFamily W x)
    (z : (p : Fin (T.width + 1)) → (i : Nat) → i < D.count p.val → W.obj (D.level + 1))
    (h0 : ∀ (p : Fin (T.width + 1)) (hp : 0 < D.count p.val),
      gsFace W (Nat.lt_succ_self _) Globe.Face.sigma (z p 0 hp)
        = gsFace W (D.long_gt p.val p.isLt hp) Globe.Face.tau (x p))
    (h1 : ∀ (p : Fin (T.width + 1)) (i : Nat) (hi : i + 1 < D.count p.val),
      gsFace W (Nat.lt_succ_self _) Globe.Face.sigma (z p (i + 1) hi)
        = gsFace W (Nat.lt_succ_self _) Globe.Face.tau (z p i (Nat.lt_of_succ_lt hi)))
    (p : Fin (T.width + 1)) (i : Nat) (hi : i < D.count p.val) :
    ((T.insertDisks D).familyHom W (D.insertFamily W x z)
      (D.isFamily_insertFamily W hx z h0 h1)).app _ (D.newDisk p i hi) = z p i hi := by
  have hle : (T.insertDisks D).label (Sum.inl (D.newPos p i hi)) ≤ D.level + 1 :=
    Nat.le_of_eq (D.long_newPos p i hi)
  show W.restrict _ (D.insertFamily W x z (D.newPos p i hi)) = z p i hi
  rw [D.insertFamily_newPos W x z (D.newPos p i hi) p i hi rfl hle]
  refine Eq.trans (W.restrict_comp _ _ (z p i hi)).symm ?_
  refine Eq.trans (congrArg (fun f => W.restrict f (z p i hi)) (Globe.eq_id _ _)) ?_
  exact W.restrict_id _ (z p i hi)

/-- Insertion data with fewer disks (blueprint def:table-insert-disks-fewer (1)). For numbers
`N'(p)` with `N'(p) ≤ N(p)` at every position `p ≤ k`, these are the insertion data `D'` with level
`d` and numbers `N'(p)`; their conditions hold because `N'(p) > 0` implies `N(p) > 0`. -/
def withCount (D : T.InsertDisksData) (N' : Nat → Nat)
    (h : ∀ p : Nat, p < T.width + 1 → N' p ≤ D.count p) : T.InsertDisksData where
  level := D.level
  count := N'
  long_gt p hp hc := D.long_gt p hp (Nat.lt_of_lt_of_le hc (h p hp))
  short_lt j hj hc := D.short_lt j hj (Nat.lt_of_lt_of_le hc (h (j + 1) (Nat.succ_lt_succ hj)))

/-- The map from the insertion of fewer disks (blueprint def:table-insert-disks-fewer (2)): the
morphism of globular sets `⌈x'⌉ : [insert(T; D')] → [insert(T; D)]` named by the combined family
`x'` of the old disks of `insert(T; D)` and its inserted disks `m̃_{p,i}`, `i < N'(p)`. The
hypotheses of `isFamily_insertFamily` come from lem:table-insert-disks-glue. -/
noncomputable def fewerMap (D : T.InsertDisksData) (N' : Nat → Nat)
    (h : ∀ p : Nat, p < T.width + 1 → N' p ≤ D.count p) :
    PresheafHom (T.insertDisks (D.withCount N' h)).cellSet (T.insertDisks D).cellSet :=
  (T.insertDisks (D.withCount N' h)).familyHom (T.insertDisks D).cellSet
    ((D.withCount N' h).insertFamily (T.insertDisks D).cellSet D.oldDisk
      (fun p i hi => D.newDisk p i (Nat.lt_of_lt_of_le hi (h p.val p.isLt))))
    ((D.withCount N' h).isFamily_insertFamily (T.insertDisks D).cellSet D.isFamily_oldDisk
      (fun p i hi => D.newDisk p i (Nat.lt_of_lt_of_le hi (h p.val p.isLt)))
      (fun p hp => D.newDisk_source_zero p (Nat.lt_of_lt_of_le hp (h p.val p.isLt)))
      (fun p i hi => D.newDisk_source_succ p i (Nat.lt_of_lt_of_le hi (h p.val p.isLt))))

/-- Inserting fewer disks (blueprint cor:table-insert-disks-fewer, old disks). For insertion data
`D` and numbers `N'(p) ≤ N(p)` at the positions `p ≤ k`, the map from the insertion of fewer
disks sends the old disk `m̄_j` of `insert(T; D')` to the old disk `m̄_j` of `insert(T; D)`,
for `j ≤ k`. -/
theorem fewerMap_oldDisk (D : T.InsertDisksData) (N' : Nat → Nat)
    (h : ∀ p : Nat, p < T.width + 1 → N' p ≤ D.count p) (j : Fin (T.width + 1)) :
    (D.fewerMap N' h).app _ ((D.withCount N' h).oldDisk j) = D.oldDisk j :=
  (D.withCount N' h).familyHom_insertFamily_old (T.insertDisks D).cellSet D.isFamily_oldDisk
    (fun p i hi => D.newDisk p i (Nat.lt_of_lt_of_le hi (h p.val p.isLt)))
    (fun p hp => D.newDisk_source_zero p (Nat.lt_of_lt_of_le hp (h p.val p.isLt)))
    (fun p i hi => D.newDisk_source_succ p i (Nat.lt_of_lt_of_le hi (h p.val p.isLt))) j

/-- Inserting fewer disks (blueprint cor:table-insert-disks-fewer, inserted disks). For `D` and
`N'(p) ≤ N(p)` at the positions `p ≤ k`, the map sends `m̃_{p,i}` of `insert(T; D')` to `m̃_{p,i}`
of `insert(T; D)`, for `p ≤ k` and `i < N'(p)` (hence `i < N(p)`). -/
theorem fewerMap_newDisk (D : T.InsertDisksData) (N' : Nat → Nat)
    (h : ∀ p : Nat, p < T.width + 1 → N' p ≤ D.count p) (p : Fin (T.width + 1)) (i : Nat)
    (hi : i < N' p.val) :
    (D.fewerMap N' h).app _ ((D.withCount N' h).newDisk p i hi)
      = D.newDisk p i (Nat.lt_of_lt_of_le hi (h p.val p.isLt)) :=
  (D.withCount N' h).familyHom_insertFamily_new (T.insertDisks D).cellSet D.isFamily_oldDisk
    (fun p i hi => D.newDisk p i (Nat.lt_of_lt_of_le hi (h p.val p.isLt)))
    (fun p hp => D.newDisk_source_zero p (Nat.lt_of_lt_of_le hp (h p.val p.isLt)))
    (fun p i hi => D.newDisk_source_succ p i (Nat.lt_of_lt_of_le hi (h p.val p.isLt))) p i hi

end Table.InsertDisksData

end HomotopyHypothesis.Globular
