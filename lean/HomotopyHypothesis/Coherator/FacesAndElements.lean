import HomotopyHypothesis.Coherator.PairSum
import HomotopyHypothesis.Models.Main

/-!
# Faces of cells and elements of binary sums

This file formalizes the blueprint section "Faces of cells and elements of binary sums"
(`sec:composite-cells`, chapter/coherators/cells.tex) of the chapter "Coherators": faces of cells
of a presheaf in every codimension (`def:iterated-face`, `lem:iterated-face-face`), and the
elements of a model at a binary globular sum (`def:pair-element`, `lem:pair-element-components`,
`lem:pair-element`, `lem:pair-element-extend`).

The composites and reversals of the cells of a model (Coherator/Composites.lean) are
restrictions of the elements of binary sums defined here. The
element `⟨u, v⟩ ∈ Y(D_p ∗_j D_q)` (`pairElt`) is the amalgamation, over the chosen colimit
cocone of `Table.pair p j q`, of the family `pairFamily`: `u` at position 0, `v` at position 1,
and `t_j v` at the short vertex; it is compatible by the gluing hypothesis `s_j u = t_j v`
(`pairFamily_isCompatible`). Everything about it is read off through the two legs
(`pairElt_leg0`, `pairElt_leg1`, `pairElt_ext`), including its restrictions along the
extensions (`pairElt_restrict_ext1`, `pairElt_restrict_ext0`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension}

/-! ### Iterated faces -/

/-- **Faces of a cell in every dimension** (blueprint `def:iterated-face`). The face of label
`e` of a `b`-cell `x` of a presheaf `X`, in dimension `a < b`: the restriction of `x` along
`ι(e_{a,b})`, written `s_a x` for `e = σ` and `t_a x` for `e = τ`. By definition it is the face
`gsFace (X.restrictAlong E.incl) h e x` of `x` as a cell of the underlying globular set `ι^* X`
(`def:underlying-globular-set`, written `globCells X` in FreeModels/FreeDefs.lean; `gsFace` is in
Globular/GlobeFace.lean). It is a definition of its own so that the face equations of this
chapter are stated for cells of presheaves. -/
def cellFace (X : Presheaf E.cat) {a b : Nat} (h : a < b) (e : Globe.Face) (x : X.Cell b) :
    X.Cell a :=
  X.restrict (E.incl.map (Globe.face a b h e)) x

/-- In codimension one the face is the source or the target (blueprint `def:iterated-face`). -/
theorem cellFace_succ (X : Presheaf E.cat) (m : Nat) (e : Globe.Face) (x : X.Cell (m + 1)) :
    cellFace X (Nat.lt_succ_self m) e x = X.restrictCell e x := rfl

/-- **Faces of faces** (blueprint `lem:iterated-face-face`). A face of a face is a face, with
the label of the lower one: `e_a(e'_b x) = e_a x` for `a < b < c`, whatever `e'`. This is
`gsFace_gsFace` for the underlying globular set, by the definitional equation recorded at
`cellFace`. -/
theorem cellFace_cellFace (X : Presheaf E.cat) {a b c : Nat} (h : a < b) (h' : b < c)
    (e e' : Globe.Face) (x : X.Cell c) :
    cellFace X h e (cellFace X h' e' x) = cellFace X (Nat.lt_trans h h') e x :=
  gsFace_gsFace (X.restrictAlong E.incl) h h' e e' x

/-- **Faces under morphisms** (blueprint `lem:iterated-face-face`). Morphisms of presheaves
commute with faces. -/
theorem cellFace_map {X Y : Presheaf E.cat} (g : PresheafHom X Y) {a b : Nat} (h : a < b)
    (e : Globe.Face) (x : X.Cell b) :
    g.app _ (cellFace X h e x) = cellFace Y h e (g.app _ x) :=
  g.naturality _ x

/-- Faces of an `(m+1)`-cell whose source lies in a sub-presheaf. Let `A` be a sub-presheaf of a
presheaf `X` and `z` an `(m+1)`-cell of `X` whose source lies in `A`. Then every face
`ε_{j,m+1}^* z` with `j < m` lies in `A`, since it is a face of `s(z)` (`lem:iterated-face-face`).
No blueprint node of its own. -/
theorem cellFace_mem_of_src_mem {X : Presheaf E.cat} (A : SubPresheaf X) {m : Nat}
    (z : X.Cell (m + 1)) (hz : A.mem _ (X.src z)) {j : Nat} (hj : j < m) (ε : Globe.Face) :
    A.mem _ (cellFace X (Nat.lt_trans hj (Nat.lt_succ_self m)) ε z) := by
  have h₁ : cellFace X (Nat.lt_trans hj (Nat.lt_succ_self m)) ε z = cellFace X hj ε (X.src z) :=
    (cellFace_cellFace X hj (Nat.lt_succ_self m) ε Globe.Face.sigma z).symm
  rw [h₁]
  exact A.restrict_mem _ hz

/-- Faces of an `(m+1)`-cell whose source and target lie in a sub-presheaf. Let `A` be a
sub-presheaf of a presheaf `X` and `z` an `(m+1)`-cell of `X` whose source and target lie in `A`.
Then every face `ε_{i,m+1}^* z`, `i ≤ m`, lies in `A`: for `i = m` it is the source or the target,
and for `i < m` it is a face of the source (`cellFace_mem_of_src_mem`). No blueprint node of its
own. -/
theorem cellFace_mem_of_src_tgt_mem {X : Presheaf E.cat} (A : SubPresheaf X) {m : Nat}
    (z : X.Cell (m + 1)) (hs : A.mem _ (X.src z)) (ht : A.mem _ (X.tgt z)) (i : Nat)
    (hi : i < m + 1) (ε : Globe.Face) : A.mem _ (cellFace X hi ε z) := by
  cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
  | inl hlt => exact cellFace_mem_of_src_mem A z hs hlt ε
  | inr heq =>
    subst heq
    cases ε with
    | sigma => exact hs
    | tau => exact ht

/-! ### Elements of a binary sum -/

/-- A model sends the chosen cocone of the binary table to a limit: `def:model` at the table
`Table.pair`, with `chosenCocone_isColimit` (no blueprint node of its own). -/
theorem pair_sendsToLimit (Y : Mod E) {p j q : Nat} (hp : j < p) (hq : j < q) :
    Y.val.SendsToLimit (chosenCocone E (Table.pair p j q hp hq)) :=
  Y.property (Table.pair p j q hp hq) (chosenCocone E (Table.pair p j q hp hq))
    (chosenCocone_isColimit E (Table.pair p j q hp hq))

/-- **The family amalgamated by the element of a binary sum** (blueprint `def:pair-element`,
the family `s` there). The family over the binary table with `u` at position 0, `v` at position
1, and `t_j v` at the short vertex. -/
def pairFamily (Y : Mod E) {p j q : Nat} (hp : j < p) (hq : j < q) (u : Y.val.Cell p)
    (v : Y.val.Cell q) :
    (x : Zigzag.Vert 1) → Y.val.obj ((Functor.comp E.incl (Table.pair p j q hp hq).functor).obj x)
  | Sum.inl ⟨0, _⟩ => u
  | Sum.inl ⟨_ + 1, _⟩ => v
  | Sum.inr _ => cellFace Y.val hq Globe.Face.tau v

/-- The family `pairFamily` is compatible by the gluing hypothesis `s_j u = t_j v`. Along the
left edge (the σ-face to position 0) this is the hypothesis; along the right edge (the τ-face to
position 1) it holds by definition. The check is edge by edge (`Presheaf.isCompatible_of_edge`).
No blueprint node of its own: it is the well-definedness of `def:pair-element`. -/
theorem pairFamily_isCompatible (Y : Mod E) {p j q : Nat} (hp : j < p) (hq : j < q)
    (u : Y.val.Cell p) (v : Y.val.Cell q)
    (h : cellFace Y.val hp Globe.Face.sigma u = cellFace Y.val hq Globe.Face.tau v) :
    Y.val.IsCompatible (Functor.comp E.incl (Table.pair p j q hp hq).functor)
      (pairFamily Y hp hq u v) :=
  @Presheaf.isCompatible_of_edge (Zigzag.graph 1) E.cat Y.val
    (Functor.comp E.incl (Table.pair p j q hp hq).functor) (pairFamily Y hp hq u v)
    (fun {a b} e => by
      have hm : (Functor.comp E.incl (Table.pair p j q hp hq).functor).map
            (Path.cons e (Path.nil b))
          = E.incl.map ((Table.pair p j q hp hq).edgeHom e) :=
        congrArg (fun t => E.incl.map t) ((Table.pair p j q hp hq).mapPath_edge e)
      refine Eq.trans (congrArg (fun t => Y.val.restrict t (pairFamily Y hp hq u v b)) hm) ?_
      cases e with
      | left i =>
        match i with
        | ⟨0, _⟩ => exact h
      | right i =>
        match i with
        | ⟨0, _⟩ => rfl)

/-- **The element of a binary globular sum with two given components** (blueprint
`def:pair-element`). For `u ∈ Y_p` and `v ∈ Y_q` with `s_j u = t_j v`, the element
`⟨u, v⟩ ∈ Y(D_p ∗_j D_q)`: the amalgamation of `pairFamily`, which exists and is unique since `Y`
is a model. -/
noncomputable def pairElt (Y : Mod E) {p j q : Nat} (hp : j < p) (hq : j < q)
    (u : Y.val.Cell p) (v : Y.val.Cell q)
    (h : cellFace Y.val hp Globe.Face.sigma u = cellFace Y.val hq Globe.Face.tau v) :
    Y.val.obj (pairSum E p j q hp hq) :=
  (pair_sendsToLimit Y hp hq).amalgam (pairFamily Y hp hq u v)
    (pairFamily_isCompatible Y hp hq u v h)

/-- **The components of the element `⟨u, v⟩`**, at position 0 (blueprint
`lem:pair-element-components`). Restricted along the leg `ℓ₀`, the element `⟨u, v⟩` is `u`. -/
theorem pairElt_leg0 (Y : Mod E) {p j q : Nat} (hp : j < p) (hq : j < q)
    (u : Y.val.Cell p) (v : Y.val.Cell q)
    (h : cellFace Y.val hp Globe.Face.sigma u = cellFace Y.val hq Globe.Face.tau v) :
    Y.val.restrict (pairLeg0 E p j q hp hq) (pairElt Y hp hq u v h) = u :=
  (pair_sendsToLimit Y hp hq).amalgam_leg (pairFamily Y hp hq u v)
    (pairFamily_isCompatible Y hp hq u v h) Table.pairV0

/-- **The components of the element `⟨u, v⟩`**, at position 1 (blueprint
`lem:pair-element-components`). Restricted along the leg `ℓ₁`, the element `⟨u, v⟩` is `v`. -/
theorem pairElt_leg1 (Y : Mod E) {p j q : Nat} (hp : j < p) (hq : j < q)
    (u : Y.val.Cell p) (v : Y.val.Cell q)
    (h : cellFace Y.val hp Globe.Face.sigma u = cellFace Y.val hq Globe.Face.tau v) :
    Y.val.restrict (pairLeg1 E p j q hp hq) (pairElt Y hp hq u v h) = v :=
  (pair_sendsToLimit Y hp hq).amalgam_leg (pairFamily Y hp hq u v)
    (pairFamily_isCompatible Y hp hq u v h) Table.pairV1

/-- **Elements of a binary globular sum are determined by their components** (blueprint
`lem:pair-element`). Two elements of `Y(D_p ∗_j D_q)` with the same components are equal. -/
theorem pairElt_ext (Y : Mod E) {p j q : Nat} (hp : j < p) (hq : j < q)
    (w w' : Y.val.obj (pairSum E p j q hp hq))
    (h0 : Y.val.restrict (pairLeg0 E p j q hp hq) w = Y.val.restrict (pairLeg0 E p j q hp hq) w')
    (h1 : Y.val.restrict (pairLeg1 E p j q hp hq) w = Y.val.restrict (pairLeg1 E p j q hp hq) w') :
    w = w' := by
  -- The leg at the short vertex is the leg at position 0 after the σ-face (`leg_comp` along
  -- the left edge), so agreement there follows from `h0`.
  have hs : ∀ z : Y.val.obj (pairSum E p j q hp hq),
      Y.val.restrict
          ((chosenCocone E (Table.pair p j q hp hq)).leg (Sum.inr ⟨0, Nat.zero_lt_one⟩)) z
        = Y.val.restrict ((Functor.comp E.incl (Table.pair p j q hp hq).functor).map
              (Path.cons (G := Zigzag.graph 1) (Zigzag.Edge.left ⟨0, Nat.zero_lt_one⟩)
                (Path.nil _)))
            (Y.val.restrict (pairLeg0 E p j q hp hq) z) := fun z =>
    Eq.trans (congrArg (fun t => Y.val.restrict t z)
        ((chosenCocone E (Table.pair p j q hp hq)).leg_comp
          (Path.cons (Zigzag.Edge.left ⟨0, Nat.zero_lt_one⟩) (Path.nil _))).symm)
      (Y.val.restrict_comp _ _ z)
  refine (pair_sendsToLimit Y hp hq).ext w w' (fun x => ?_)
  match x with
  | Sum.inl ⟨0, _⟩ => exact h0
  | Sum.inl ⟨1, _⟩ => exact h1
  | Sum.inr ⟨0, _⟩ =>
    exact Eq.trans (hs w) (Eq.trans (congrArg (Y.val.restrict _) h0) (hs w').symm)

/-- **Elements of a binary globular sum under morphisms** (blueprint `lem:pair-element`).
Morphisms of models carry the element with components `u`, `v` to the element with components
`g(u)`, `g(v)`. -/
theorem pairElt_map {Y Y' : Mod E} (g : (modelCat E).Hom Y Y') {p j q : Nat} (hp : j < p)
    (hq : j < q) (u : Y.val.Cell p) (v : Y.val.Cell q)
    (h : cellFace Y.val hp Globe.Face.sigma u = cellFace Y.val hq Globe.Face.tau v) :
    g.app _ (pairElt Y hp hq u v h)
      = pairElt Y' hp hq (g.app _ u) (g.app _ v)
          (Eq.trans (cellFace_map g hp Globe.Face.sigma u).symm
            (Eq.trans (congrArg (g.app _) h) (cellFace_map g hq Globe.Face.tau v))) := by
  refine pairElt_ext Y' hp hq _ _ ?_ ?_
  · exact Eq.trans (g.naturality (pairLeg0 E p j q hp hq) (pairElt Y hp hq u v h)).symm
      (Eq.trans (congrArg (g.app _) (pairElt_leg0 Y hp hq u v h))
        (pairElt_leg0 Y' hp hq (g.app _ u) (g.app _ v) _).symm)
  · exact Eq.trans (g.naturality (pairLeg1 E p j q hp hq) (pairElt Y hp hq u v h)).symm
      (Eq.trans (congrArg (g.app _) (pairElt_leg1 Y hp hq u v h))
        (pairElt_leg1 Y' hp hq (g.app _ u) (g.app _ v) _).symm)

/-- **Restricting an element of a binary globular sum along an extension**, at position 1
(blueprint `lem:pair-element-extend`). Restriction along the extension at position 1 takes the
face of the component at position 1: `ext₁(e)^* ⟨u, v⟩ = ⟨u, e_q v⟩` for `u ∈ Y_p`, `v ∈ Y_{q+1}`
with `s_j u = t_j v`. The right-hand element is glued by `s_j u = t_j v = t_j(e_q v)`, an equation
derived from the hypothesis inside the statement (`cellFace_cellFace`), not assumed. -/
theorem pairElt_restrict_ext1 (Y : Mod E) {p j q : Nat} (hp : j < p) (hq : j < q)
    (e : Globe.Face) (u : Y.val.Cell p) (v : Y.val.Cell (q + 1))
    (h : cellFace Y.val hp Globe.Face.sigma u
      = cellFace Y.val (Nat.lt_succ_of_lt hq) Globe.Face.tau v) :
    Y.val.restrict (pairExt1 E p j q hp hq e) (pairElt Y hp (Nat.lt_succ_of_lt hq) u v h)
      = pairElt Y hp hq u (cellFace Y.val (Nat.lt_succ_self q) e v)
          (Eq.trans h
            (cellFace_cellFace Y.val hq (Nat.lt_succ_self q) Globe.Face.tau e v).symm) := by
  refine pairElt_ext Y hp hq _ _ ?_ ?_
  · calc Y.val.restrict (pairLeg0 E p j q hp hq)
          (Y.val.restrict (pairExt1 E p j q hp hq e) (pairElt Y hp (Nat.lt_succ_of_lt hq) u v h))
        = Y.val.restrict (pairLeg0 E p j (q + 1) hp (Nat.lt_succ_of_lt hq))
            (pairElt Y hp (Nat.lt_succ_of_lt hq) u v h) :=
          Eq.trans (Y.val.restrict_comp _ _ _).symm
            (congrArg (fun f => Y.val.restrict f (pairElt Y hp (Nat.lt_succ_of_lt hq) u v h))
              (pairExt1_leg0 E p j q hp hq e))
      _ = u := pairElt_leg0 Y hp (Nat.lt_succ_of_lt hq) u v h
      _ = _ := (pairElt_leg0 Y hp hq u (cellFace Y.val (Nat.lt_succ_self q) e v) _).symm
  · calc Y.val.restrict (pairLeg1 E p j q hp hq)
          (Y.val.restrict (pairExt1 E p j q hp hq e) (pairElt Y hp (Nat.lt_succ_of_lt hq) u v h))
        = Y.val.restrict (E.cat.comp (pairLeg1 E p j (q + 1) hp (Nat.lt_succ_of_lt hq))
              (E.incl.map (Globe.face q (q + 1) (Nat.lt_succ_self q) e)))
            (pairElt Y hp (Nat.lt_succ_of_lt hq) u v h) :=
          Eq.trans (Y.val.restrict_comp _ _ _).symm
            (congrArg (fun f => Y.val.restrict f (pairElt Y hp (Nat.lt_succ_of_lt hq) u v h))
              (pairExt1_leg1 E p j q hp hq e))
      _ = cellFace Y.val (Nat.lt_succ_self q) e v :=
          Eq.trans (Y.val.restrict_comp _ _ _)
            (congrArg (Y.val.restrict (E.incl.map (Globe.face q (q + 1) (Nat.lt_succ_self q) e)))
              (pairElt_leg1 Y hp (Nat.lt_succ_of_lt hq) u v h))
      _ = _ := (pairElt_leg1 Y hp hq u (cellFace Y.val (Nat.lt_succ_self q) e v) _).symm

/-- **Restricting an element of a binary globular sum along an extension**, at position 0
(blueprint `lem:pair-element-extend`). Restriction along the extension at position 0 takes the
face of the component at position 0: `ext₀(e)^* ⟨u, v⟩ = ⟨e_p u, v⟩` for `u ∈ Y_{p+1}`, `v ∈ Y_q`
with `s_j u = t_j v`. The right-hand element is glued by `s_j(e_p u) = s_j u = t_j v`, an
equation derived from the hypothesis inside the statement, not assumed. -/
theorem pairElt_restrict_ext0 (Y : Mod E) {p j q : Nat} (hp : j < p) (hq : j < q)
    (e : Globe.Face) (u : Y.val.Cell (p + 1)) (v : Y.val.Cell q)
    (h : cellFace Y.val (Nat.lt_succ_of_lt hp) Globe.Face.sigma u
      = cellFace Y.val hq Globe.Face.tau v) :
    Y.val.restrict (pairExt0 E p j q hp hq e) (pairElt Y (Nat.lt_succ_of_lt hp) hq u v h)
      = pairElt Y hp hq (cellFace Y.val (Nat.lt_succ_self p) e u) v
          (Eq.trans
            (cellFace_cellFace Y.val hp (Nat.lt_succ_self p) Globe.Face.sigma e u) h) := by
  refine pairElt_ext Y hp hq _ _ ?_ ?_
  · calc Y.val.restrict (pairLeg0 E p j q hp hq)
          (Y.val.restrict (pairExt0 E p j q hp hq e) (pairElt Y (Nat.lt_succ_of_lt hp) hq u v h))
        = Y.val.restrict (E.cat.comp (pairLeg0 E (p + 1) j q (Nat.lt_succ_of_lt hp) hq)
              (E.incl.map (Globe.face p (p + 1) (Nat.lt_succ_self p) e)))
            (pairElt Y (Nat.lt_succ_of_lt hp) hq u v h) :=
          Eq.trans (Y.val.restrict_comp _ _ _).symm
            (congrArg (fun f => Y.val.restrict f (pairElt Y (Nat.lt_succ_of_lt hp) hq u v h))
              (pairExt0_leg0 E p j q hp hq e))
      _ = cellFace Y.val (Nat.lt_succ_self p) e u :=
          Eq.trans (Y.val.restrict_comp _ _ _)
            (congrArg (Y.val.restrict (E.incl.map (Globe.face p (p + 1) (Nat.lt_succ_self p) e)))
              (pairElt_leg0 Y (Nat.lt_succ_of_lt hp) hq u v h))
      _ = _ := (pairElt_leg0 Y hp hq (cellFace Y.val (Nat.lt_succ_self p) e u) v _).symm
  · calc Y.val.restrict (pairLeg1 E p j q hp hq)
          (Y.val.restrict (pairExt0 E p j q hp hq e) (pairElt Y (Nat.lt_succ_of_lt hp) hq u v h))
        = Y.val.restrict (pairLeg1 E (p + 1) j q (Nat.lt_succ_of_lt hp) hq)
            (pairElt Y (Nat.lt_succ_of_lt hp) hq u v h) :=
          Eq.trans (Y.val.restrict_comp _ _ _).symm
            (congrArg (fun f => Y.val.restrict f (pairElt Y (Nat.lt_succ_of_lt hp) hq u v h))
              (pairExt0_leg1 E p j q hp hq e))
      _ = v := pairElt_leg1 Y (Nat.lt_succ_of_lt hp) hq u v h
      _ = _ := (pairElt_leg1 Y hp hq (cellFace Y.val (Nat.lt_succ_self p) e u) v _).symm

end HomotopyHypothesis.Model
