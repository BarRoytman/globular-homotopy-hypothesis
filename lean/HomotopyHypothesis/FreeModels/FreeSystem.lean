import HomotopyHypothesis.FreeModels.FreeDefs

/-!
# Families of cells indexed by a globular set

Families of cells indexed by the cells of a globular set, and when they form a morphism of
globular sets; the pair of two cells. Blueprint chapter "Free models on globular sets"
(`ch:free-models`), section "Free models on globular sets" (`sec:free-on`): `def:pair-or-first`,
`lem:pair-or-first`, `lem:maps-from-faces`, `def:hom-of-faces` and part (1) of
`lem:faces-of-formula`. These enter the proofs of `thm:free-on-exists` and
`thm:free-on-relative-complex`.

Let `W` be a globular set and `X` a presheaf on a globular extension `E`. The face of label `e` of
a `b`-cell `v` of `W` in dimension `a < b` is the restriction `W.restrict (Globe.face a b h e) v`
along the face of globes (`def:globe-face`); the statements write it so, as the blueprint does,
and the proofs use its name `gsFace W h e v` (Globular/GlobeFace.lean), equal to it by definition.
* `pairOrFirst X a b` is the pair `par(a, b)` of two `m`-cells of `X`: `(a, b)` when they are
  parallel, and `(a, a)` otherwise (`def:pair-or-first`). It is the boundary formula of the
  standard system (FreeModels/FreeRelative.lean); its source is `a` in both cases
  (`pairOrFirst_src`), the boundary datum of a cell is the pair of its source and its target
  (`bdryOf_eq_pairOrFirst`), and morphisms of presheaves carry it along on parallel cells
  (`pairOrFirst_map`) (`lem:pair-or-first`). Only the first case is meant; the second makes the
  pair a boundary datum for all `a` and `b` (`rem:pair-or-first`).
* A family `φ` of cells of `X`, one for each cell of `W` in sets `D_n` closed under faces in
  codimension one, each member of which either has the faces prescribed by `W` or has as boundary
  datum the pair of the values at its two faces, has the faces prescribed by `W` everywhere on
  `D` (`restrictCell_of_pairOrFirst`, `lem:faces-of-formula`, part (1)). The second case of
  `par` never occurs: by induction on the dimension, the values at the two faces of a cell are
  parallel (`parallel_of_restrictCell`), since the faces of faces agree in `W` (`gsFace_gsFace`).
* A family on sets `D_n` closed under all faces that has the faces prescribed by `W` in
  codimension one has them in every codimension (`gsFace_of_restrictCell`,
  `lem:maps-from-faces`, part (1)).
* So a family of maps `φ_n : W_n → X_n` commuting with the codimension-one faces is a morphism of
  globular sets `W → ι^* X` (`homOfFaces`, `def:hom-of-faces`): every morphism of globes is an
  identity or a face (`Globe.hom_eq_face_of_lt`, `rem:globe-description`;
  `lem:maps-from-faces`, part (2)).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension}

open Classical in
/-- The pair of two cells (`def:pair-or-first`). For two `m`-cells `a` and `b` of a presheaf `X`,
the parallel pair `par(a, b)`, which is `(a, b)` if `a` and `b` are parallel and `(a, a)`
otherwise. It gives the boundary formulas of the standard system (`def:standard-system`). -/
noncomputable def pairOrFirst (X : Presheaf E.cat) {m : Nat} (a b : X.Cell m) : X.PairOf m :=
  if h : X.Parallel m a b then ⟨a, b, h⟩ else ⟨a, a, Presheaf.parallel_of_bdryOf_eq m a a rfl⟩

/-- On parallel cells `a` and `b`, `par(a, b) = (a, b)`: the first case of `def:pair-or-first`,
which the library states separately (`rem:pair-or-first`); no blueprint node of its own. -/
theorem pairOrFirst_of_parallel (X : Presheaf E.cat) {m : Nat} (a b : X.Cell m)
    (h : X.Parallel m a b) : pairOrFirst X a b = ⟨a, b, h⟩ :=
  dite_eq_left h

/-- The source of `par(a, b)` is `a`, whether or not `a` and `b` are parallel
(`lem:pair-or-first`, part (1)). -/
theorem pairOrFirst_src (X : Presheaf E.cat) {m : Nat} (a b : X.Cell m) :
    (pairOrFirst X a b).src = a := by
  by_cases h : X.Parallel m a b
  · exact congrArg Presheaf.PairOf.src (pairOrFirst_of_parallel X a b h)
  · exact congrArg Presheaf.PairOf.src
      (dite_eq_right h : pairOrFirst X a b = ⟨a, a, Presheaf.parallel_of_bdryOf_eq m a a rfl⟩)

/-- The boundary datum of an `(m + 1)`-cell `x` of `X` is the pair of its source and its target,
which are parallel (`lem:presheaf-src-tgt-parallel`). For `src(x) = a` and `tgt(x) = b`,
`∂x = par(a, b)` (`lem:pair-or-first`, part (2)). -/
theorem bdryOf_eq_pairOrFirst (X : Presheaf E.cat) {m : Nat} (x : X.Cell (m + 1))
    {a b : X.Cell m} (ha : X.src x = a) (hb : X.tgt x = b) :
    X.bdryOf (m + 1) x = pairOrFirst X a b := by
  subst ha
  subst hb
  exact (pairOrFirst_of_parallel X _ _ (X.parallel_src_tgt m x)).symm

/-- A morphism of presheaves `k : X → Y` carries the pair of parallel cells to the pair of their
images: `par(k(a), k(b)) = k(par(a, b))` for `a` and `b` parallel (`lem:pair-or-first`, part (3)),
both sides being `(k(a), k(b))` (`lem:presheaf-map-parallel`). -/
theorem pairOrFirst_map {X Y : Presheaf E.cat} (k : PresheafHom X Y) {m : Nat} (a b : X.Cell m)
    (h : X.Parallel m a b) :
    pairOrFirst Y (k.app _ a) (k.app _ b) = Presheaf.PairOf.map k (pairOrFirst X a b) := by
  rw [pairOrFirst_of_parallel X a b h]
  exact pairOrFirst_of_parallel Y _ _ (Presheaf.map_parallel k m a b h)

/-- A cell whose boundary datum is the parallel pair `(c_σ, c_τ)` has the source `c_σ` and the
target `c_τ` (`lem:presheaf-bdry-face`, part (1)). A step of the proof of `lem:faces-of-formula`;
no blueprint node of its own. -/
theorem restrictCell_of_bdryOf_eq (X : Presheaf E.cat) {m : Nat} (x : X.Cell (m + 1))
    (c : Globe.Face → X.Cell m) (hp : X.Parallel m (c Globe.Face.sigma) (c Globe.Face.tau))
    (h : X.bdryOf (m + 1) x = (⟨c Globe.Face.sigma, c Globe.Face.tau, hp⟩ : X.PairOf m)) :
    ∀ e : Globe.Face, X.restrictCell e x = c e := by
  intro e
  have h₁ : X.restrictCell e x = Presheaf.PairOf.face (X.bdryOf (m + 1) x) e :=
    (X.bdryOf_face x e).symm
  rw [h] at h₁
  cases e with
  | sigma => exact h₁
  | tau => exact h₁

/-- The values of a family `φ` at the two faces of an `(m + 2)`-cell `v` are parallel when `φ` has
the faces prescribed by `W` in dimension `m + 1`: the faces of the two faces of `v` are the same
cells of `W` (`gsFace_gsFace`, `lem:globe-comp-face`). The family is defined on sets `D_n` of cells
of `W` closed under faces in codimension one. The induction step of the proof of
`lem:faces-of-formula`, part (1); no blueprint node of its own. -/
theorem parallel_of_restrictCell {W : Presheaf Globe.category} {X : Presheaf E.cat}
    {D : (n : Nat) → W.obj n → Prop}
    (hD : ∀ (m : Nat) (e : Globe.Face) (v : W.obj (m + 1)), D (m + 1) v →
      D m (gsFace W (Nat.lt_succ_self m) e v))
    (φ : (n : Nat) → (v : W.obj n) → D n v → X.Cell n) {m : Nat}
    (hm : ∀ (v : W.obj (m + 1)) (hv : D (m + 1) v) (e : Globe.Face),
      X.restrictCell e (φ (m + 1) v hv) = φ m (gsFace W (Nat.lt_succ_self m) e v) (hD m e v hv))
    (v : W.obj (m + 2)) (hσ : D (m + 1) (gsFace W (Nat.lt_succ_self (m + 1)) Globe.Face.sigma v))
    (hτ : D (m + 1) (gsFace W (Nat.lt_succ_self (m + 1)) Globe.Face.tau v)) :
    X.Parallel (m + 1) (φ (m + 1) (gsFace W (Nat.lt_succ_self (m + 1)) Globe.Face.sigma v) hσ)
      (φ (m + 1) (gsFace W (Nat.lt_succ_self (m + 1)) Globe.Face.tau v) hτ) := by
  have hcong : ∀ (u u' : W.obj m) (huu : u = u') (p : D m u) (q : D m u'),
      φ m u p = φ m u' q := by
    intro u u' huu
    subst huu
    intro p q
    rfl
  have hface : ∀ e' : Globe.Face,
      X.restrictCell e' (φ (m + 1) (gsFace W (Nat.lt_succ_self (m + 1)) Globe.Face.sigma v) hσ)
        = X.restrictCell e'
          (φ (m + 1) (gsFace W (Nat.lt_succ_self (m + 1)) Globe.Face.tau v) hτ) := by
    intro e'
    have hσ' := gsFace_gsFace W (Nat.lt_succ_self m) (Nat.lt_succ_self (m + 1)) e'
      Globe.Face.sigma v
    have hτ' := gsFace_gsFace W (Nat.lt_succ_self m) (Nat.lt_succ_self (m + 1)) e'
      Globe.Face.tau v
    refine Eq.trans (hm _ hσ e') ?_
    refine Eq.trans ?_ (hm _ hτ e').symm
    exact hcong _ _ (Eq.trans hσ' hτ'.symm) _ _
  exact ⟨hface Globe.Face.sigma, hface Globe.Face.tau⟩

/-- Families of cells bounded by the pair of their faces (`lem:faces-of-formula`, part (1)). Let
`D_n` be sets of cells of `W` closed under faces in codimension one, and `φ` a family of cells of
`X` on them such that each `φ_{m+1}(v)` either has the faces prescribed by `W` or has as boundary
datum the pair `par(φ_m(σ v), φ_m(τ v))` of the values at the two faces of `v`. Then every
`φ_{m+1}(v)` has the faces prescribed by `W`. By induction on the dimension: the values at the two
faces are parallel (`parallel_of_restrictCell`), so the pair is `(φ_m(σ v), φ_m(τ v))`. -/
theorem restrictCell_of_pairOrFirst {W : Presheaf Globe.category} {X : Presheaf E.cat}
    {D : (n : Nat) → W.obj n → Prop}
    (hD : ∀ (m : Nat) (e : Globe.Face) (v : W.obj (m + 1)), D (m + 1) v →
      D m (W.restrict (Globe.face m (m + 1) (Nat.lt_succ_self m) e) v))
    (φ : (n : Nat) → (v : W.obj n) → D n v → X.Cell n)
    (hφ : ∀ (m : Nat) (v : W.obj (m + 1)) (hv : D (m + 1) v),
      (∀ e : Globe.Face, X.restrictCell e (φ (m + 1) v hv)
          = φ m (W.restrict (Globe.face m (m + 1) (Nat.lt_succ_self m) e) v) (hD m e v hv)) ∨
        X.bdryOf (m + 1) (φ (m + 1) v hv)
          = pairOrFirst X
              (φ m (W.restrict (Globe.face m (m + 1) (Nat.lt_succ_self m) Globe.Face.sigma) v)
                (hD m Globe.Face.sigma v hv))
              (φ m (W.restrict (Globe.face m (m + 1) (Nat.lt_succ_self m) Globe.Face.tau) v)
                (hD m Globe.Face.tau v hv))) :
    ∀ (m : Nat) (v : W.obj (m + 1)) (hv : D (m + 1) v) (e : Globe.Face),
      X.restrictCell e (φ (m + 1) v hv)
        = φ m (W.restrict (Globe.face m (m + 1) (Nat.lt_succ_self m) e) v) (hD m e v hv) := by
  have hstep : ∀ (m : Nat) (v : W.obj (m + 1)) (hv : D (m + 1) v),
      X.Parallel m
          (φ m (gsFace W (Nat.lt_succ_self m) Globe.Face.sigma v) (hD m Globe.Face.sigma v hv))
          (φ m (gsFace W (Nat.lt_succ_self m) Globe.Face.tau v) (hD m Globe.Face.tau v hv)) →
        ∀ e : Globe.Face, X.restrictCell e (φ (m + 1) v hv)
          = φ m (gsFace W (Nat.lt_succ_self m) e v) (hD m e v hv) := by
    intro m v hv hp
    cases hφ m v hv with
    | inl h => exact h
    | inr h =>
      exact restrictCell_of_bdryOf_eq X (φ (m + 1) v hv)
        (fun e => φ m (gsFace W (Nat.lt_succ_self m) e v) (hD m e v hv)) hp
        (Eq.trans h (pairOrFirst_of_parallel X _ _ hp))
  intro m
  induction m with
  | zero => exact fun v hv => hstep 0 v hv trivial
  | succ m ih => exact fun v hv => hstep (m + 1) v hv (parallel_of_restrictCell hD φ ih v _ _)

/-- Families of cells with the prescribed faces (`lem:maps-from-faces`, part (1)). Let `D_n` be
sets of cells of `W` closed under all faces, and `φ` a family of cells of `X` on them with the faces
prescribed by `W` in codimension one. Then for `a < b`, a label `e` and `v ∈ D_b`, the face
`e_{a,b}^* φ_b(v)` of `φ_b(v)` in the underlying globular set `ι^* X` is `φ_a(e_{a,b}^* v)`. By
induction on `b`: for `a < b - 1`, the face `e_{a,b}` of a `b`-cell is the face `e_{a,b-1}` of its
face `e_{b-1,b}`, in `W` and in `ι^* X` alike (`gsFace_gsFace`, `lem:globe-comp-face`). The face of
`φ_b(v)` is written `(globCells X).restrict (Globe.face a b h e) (φ_b v)`, which is
`gsFace (globCells X) h e (φ_b v)` by definition, and also `cellFace X h e (φ_b v)` of
Coherator/FacesAndElements.lean. Part (2), `homOfFaces_naturality`, uses the case where every
`D_n` is the set of all `n`-cells. -/
theorem gsFace_of_restrictCell {W : Presheaf Globe.category} {X : Presheaf E.cat}
    {D : (n : Nat) → W.obj n → Prop}
    (hD : ∀ (a b : Nat) (h : a < b) (e : Globe.Face) (v : W.obj b), D b v →
      D a (W.restrict (Globe.face a b h e) v))
    (φ : (n : Nat) → (v : W.obj n) → D n v → X.Cell n)
    (hφ : ∀ (m : Nat) (v : W.obj (m + 1)) (hv : D (m + 1) v) (e : Globe.Face),
      X.restrictCell e (φ (m + 1) v hv)
        = φ m (W.restrict (Globe.face m (m + 1) (Nat.lt_succ_self m) e) v)
            (hD m (m + 1) (Nat.lt_succ_self m) e v hv)) :
    ∀ (b : Nat) (v : W.obj b) (hv : D b v) {a : Nat} (h : a < b) (e : Globe.Face),
      (globCells X).restrict (Globe.face a b h e) (φ b v hv)
        = φ a (W.restrict (Globe.face a b h e) v) (hD a b h e v hv) := by
  have hcong : ∀ (a : Nat) (u u' : W.obj a) (huu : u = u') (p : D a u) (q : D a u'),
      φ a u p = φ a u' q := by
    intro a u u' huu
    subst huu
    intro p q
    rfl
  intro b
  induction b with
  | zero => exact fun _ _ a h => absurd h (Nat.not_lt_zero a)
  | succ k ih =>
    intro v hv a h e
    cases Nat.lt_or_ge a k with
    | inl hak =>
      have hvk : D k (gsFace W (Nat.lt_succ_self k) e v) :=
        hD k (k + 1) (Nat.lt_succ_self k) e v hv
      have h₁ : gsFace (globCells X) hak e
            (gsFace (globCells X) (Nat.lt_succ_self k) e (φ (k + 1) v hv))
          = gsFace (globCells X) h e (φ (k + 1) v hv) :=
        gsFace_gsFace (globCells X) hak (Nat.lt_succ_self k) e e (φ (k + 1) v hv)
      have h₂ : gsFace (globCells X) (Nat.lt_succ_self k) e (φ (k + 1) v hv)
          = φ k (gsFace W (Nat.lt_succ_self k) e v) hvk :=
        hφ k v hv e
      have h₃ : gsFace (globCells X) hak e (φ k (gsFace W (Nat.lt_succ_self k) e v) hvk)
          = φ a (gsFace W hak e (gsFace W (Nat.lt_succ_self k) e v))
              (hD a k hak e _ hvk) :=
        ih _ hvk hak e
      have h₄ : φ a (gsFace W hak e (gsFace W (Nat.lt_succ_self k) e v)) (hD a k hak e _ hvk)
          = φ a (gsFace W h e v) (hD a (k + 1) h e v hv) :=
        hcong a _ _ (gsFace_gsFace W hak (Nat.lt_succ_self k) e e v) _ _
      refine Eq.trans h₁.symm ?_
      refine Eq.trans (congrArg (gsFace (globCells X) hak e) h₂) ?_
      exact Eq.trans h₃ h₄
    | inr hka =>
      have hak : a = k := Nat.le_antisymm (Nat.le_of_lt_succ h) hka
      subst hak
      exact hφ a v hv e

/-- A family of maps `φ_n : W_n → X_n` commuting with the codimension-one faces commutes with
restriction along every morphism of globes `ψ : D_a → D_b`: `φ_a(ψ^* x) = ψ^* φ_b(x)`
(`lem:maps-from-faces`, part (2)). A morphism of globes is the identity or, when `a < b`, a face
(`Globe.hom_eq_face_of_lt`, `rem:globe-description`; there is none when `b < a`,
`lem:globe-hom-descend`), and the case of a face is `gsFace_of_restrictCell` for the sets of all
cells. -/
theorem homOfFaces_naturality {W : Presheaf Globe.category} {X : Presheaf E.cat}
    (φ : (n : Nat) → W.obj n → X.Cell n)
    (hφ : ∀ (m : Nat) (v : W.obj (m + 1)) (e : Globe.Face),
      X.restrictCell e (φ (m + 1) v)
        = φ m (W.restrict (Globe.face m (m + 1) (Nat.lt_succ_self m) e) v)) :
    ∀ (b a : Nat) (ψ : Globe.Hom a b) (x : W.obj b),
      φ a (W.restrict ψ x) = X.restrict (E.incl.map ψ) (φ b x) := by
  intro b a ψ x
  cases Nat.lt_or_ge a b with
  | inl hab =>
    refine Exists.elim (Globe.hom_eq_face_of_lt ψ hab) (fun e he => ?_)
    subst he
    have h : gsFace (globCells X) hab e (φ b x) = φ a (gsFace W hab e x) :=
      gsFace_of_restrictCell (D := fun _ _ => True) (fun _ _ _ _ _ _ => trivial)
        (fun n v _ => φ n v) (fun m v _ e => hφ m v e) b x trivial hab e
    exact h.symm
  | inr hba =>
    cases Nat.lt_or_ge b a with
    | inl hgt => exact False.elim (Globe.hom_elim_of_lt hgt ψ)
    | inr hle =>
      have hab : a = b := Nat.le_antisymm hle hba
      subst hab
      have hψ : ψ = Globe.id a := Globe.eq_id a ψ
      subst hψ
      refine Eq.trans (congrArg (φ a) (W.restrict_id a x)) ?_
      refine Eq.trans (X.restrict_id _ (φ a x)).symm ?_
      exact congrArg (fun t => X.restrict t (φ a x)) (E.incl.map_id a).symm

/-- The morphism of globular sets of a family of cells commuting with the faces
(`def:hom-of-faces`): a family of maps `φ_n : W_n → X_n` commuting with the codimension-one faces,
as a morphism of globular sets `W → ι^* X` with components `φ_n`; its naturality is
`lem:maps-from-faces`, part (2) (`homOfFaces_naturality`). -/
def homOfFaces {W : Presheaf Globe.category} {X : Presheaf E.cat}
    (φ : (n : Nat) → W.obj n → X.Cell n)
    (hφ : ∀ (m : Nat) (v : W.obj (m + 1)) (e : Globe.Face),
      X.restrictCell e (φ (m + 1) v)
        = φ m (W.restrict (Globe.face m (m + 1) (Nat.lt_succ_self m) e) v)) :
    PresheafHom W (globCells X) where
  app := φ
  naturality := fun {a b} ψ x => homOfFaces_naturality φ hφ b a ψ x

end HomotopyHypothesis.Model
